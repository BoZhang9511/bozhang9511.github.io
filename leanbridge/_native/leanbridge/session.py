"""Optional POSIX worker. Reuse one import for sequential, trusted jobs."""
from contextvars import ContextVar
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time
from textwrap import indent

from .frontend import FrontendError


_current = ContextVar("leanbridge_worker", default=None)


def current(prelude):
    s = _current.get()
    return s if s is not None and s.prelude == prelude else None


def _source(prelude):
    def read(name):
        return Path(__file__).with_name(name).read_text(encoding="utf-8")
    natural, body = read("Natural.lean").split("run_cmd do\n")
    _, verifier = read("Verifier.lean").split("run_cmd do\n")
    v = verifier[verifier.index("  let negCount := config"):]
    n = body[body.index("  let .ok json := Lean.Json.parse"):]
    worker = read("Worker.lean").replace("    -- VERIFY_BODY", indent(v, "  "))
    worker = worker.replace("    -- EXPORT_BODY", indent(n, "  "))
    return "import Lean\n" + prelude + "\n" + natural + "\n" + worker


class Session:
    """Within this context calls with the same prelude share one Lean import.

    Sequential use only. Candidate declarations are rolled back. Imported
    code, IO, mutable metaprogram state and filesystem effects are shared.
    """
    def __init__(self, prelude="import Mathlib"):
        self.prelude = prelude

    def __enter__(self):
        if not hasattr(os, "mkfifo"):
            raise FrontendError("Session requires POSIX named pipes")
        self.temp = tempfile.TemporaryDirectory(prefix="leanbridge_session_")
        root = Path(self.temp.name).resolve()
        self.path = root / "request"
        self.log = root / "output.txt"
        fifo = self.path.with_suffix(".fifo")
        source = root / "LeanBridgeSession.lean"
        source.write_text(_source(self.prelude), encoding="utf-8")
        os.mkfifo(fifo, 0o600)
        self.fd = os.open(fifo, os.O_RDWR)
        try:
            with self.log.open("wb") as log:
                self.process = subprocess.Popen(
                    ["lean", str(source)],
                    env={**os.environ, "LEANBRIDGE_SESSION":str(self.path)},
                    stdin=subprocess.DEVNULL, stdout=log, stderr=subprocess.STDOUT)
        except OSError:
            os.close(self.fd)
            self.temp.cleanup()
            raise
        self.token = _current.set(self)
        return self

    def __exit__(self, *args):
        _current.reset(self.token)
        os.close(self.fd)
        try:
            self.process.wait(timeout=3)
        except subprocess.TimeoutExpired:
            self.process.kill()
            self.process.wait()
        finally:
            self.temp.cleanup()

    def call(self, data, action, timeout, error, parse_int=int):
        done = self.path.with_suffix(".done")
        result = self.path.with_suffix(".result")
        done.unlink(missing_ok=True)
        result.unlink(missing_ok=True)
        self.path.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
        start = time.monotonic()
        os.write(self.fd, f"{action}\n".encode())
        while not done.exists():
            if self.process.poll() is not None:
                log = self.log.read_text(encoding="utf-8", errors="replace")
                raise FrontendError("Lean worker exited.\n" + log[-4000:])
            if timeout is not None and time.monotonic()-start > timeout:
                self.process.kill()
                self.process.wait()
                raise FrontendError("Lean worker timed out. Open a new session.")
            time.sleep(0.002)
        message = done.read_text(encoding="utf-8")
        if message or not result.exists():
            raise error(message or "Lean did not return a result")
        return json.loads(result.read_text(encoding="utf-8"), parse_int=parse_int)

