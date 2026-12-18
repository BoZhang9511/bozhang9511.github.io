"""JSON I/O with hex tagging beyond the interoperable integer range."""
import json
from pathlib import Path


def _pack(x):
    if type(x) is int and x.bit_length() > 53:
        return {"$hex": hex(x)}
    if isinstance(x, (list, tuple)):
        return [_pack(y) for y in x]
    if isinstance(x, dict):
        return {k: _pack(y) for k, y in x.items()}
    return x


def _unpack(d):
    if list(d) == ["$hex"]:
        return int(d["$hex"], 16)
    return d


def dumps(obj):
    return json.dumps(_pack(obj), ensure_ascii=False, separators=(",", ":")) + "\n"


def loads(s):
    return json.loads(s, object_hook=_unpack)


def save(path, obj):
    Path(path).write_text(dumps(obj), encoding="utf-8")


def load(path):
    return loads(Path(path).read_text(encoding="utf-8"))

