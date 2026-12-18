"""A quadratic system for counterexamples to Fermat's Last Theorem.

The first four natural coordinates are a, b, c and n. A solution would
refute FermatLastTheorem. The Lean proof below checks the logical polarity
of the input. It does not formalize the number-theoretic power gadget or
establish that this system is unsatisfiable.
"""
from .circuit import Circuit
from .power import _height_guard, power


COUNTEREXAMPLE = (
    "∃ a b c n : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 3 ≤ n ∧\n"
    "  a ^ n + b ^ n = c ^ n"
)

EQUIVALENCE = """by
  constructor
  · intro h
    unfold FermatLastTheorem FermatLastTheoremFor FermatLastTheoremWith at h
    push_neg at h
    obtain ⟨n, hn, a, b, c, ha, hb, hc, he⟩ := h
    exact ⟨a, b, c, n, Nat.pos_of_ne_zero ha, Nat.pos_of_ne_zero hb,
      Nat.pos_of_ne_zero hc, hn, he⟩
  · rintro ⟨a, b, c, n, ha, hb, hc, hn, he⟩ h
    exact h n hn a b c (Nat.ne_of_gt ha) (Nat.ne_of_gt hb) (Nat.ne_of_gt hc) he"""


def _relation(circuit, values=(None, None, None, None), *, minimum=3, guard_bits=None):
    """The explicit minimum and guard witness size support numerical tests."""
    a, b, c, n = (circuit.nat(v) for v in values)
    circuit.le(minimum, n)
    # The three calls share an elliptic height certificate. Each power()
    # constrains its base to be positive, including when no witness is given.
    _height_guard(circuit, bits=guard_bits)
    an, bn, cn = (power(circuit, g, n, values[3]) for g in (a, b, c))
    circuit.eq(an + bn, cn)
    return circuit


def counterexample_system() -> dict:
    """Return the polynomial rows for the unbounded existential counterexample."""
    return _relation(Circuit()).system()
