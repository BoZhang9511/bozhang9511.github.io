"""Closed propositions for the Lean 4.24.0 / Mathlib v4.24.0 frontend.

A None proof marks a statement-only entry. It makes no assertion about the
existence of a proof. The abc radical is a product over a finite set, so each
prime is counted once. Coprimality of a and b implies pairwise coprimality
when c = a+b.
"""
from __future__ import annotations

FLT = "FermatLastTheorem"
FLT_EXPANDED = (
    "∀ n : ℕ, 3 ≤ n → ∀ a b c : ℕ,\n"
    "  a ≠ 0 → b ≠ 0 → c ≠ 0 → a ^ n + b ^ n ≠ c ^ n"
)
ABC = (
    "∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧\n"
    "  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →\n"
    "    Nat.Coprime a b → a + b = c →\n"
    "    (c : ℝ) ≤ K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε)"
)
ABC_EXAMPLE = (
    "(1 : ℕ) + 8 = 9 ∧ Nat.Coprime 1 8 ∧\n"
    "  (∏ p ∈ (1 * 8 * 9 : ℕ).primeFactors, p) = 6"
)

ABC_EXAMPLE_PROOF = """by
  refine ⟨rfl, by decide, ?_⟩
  rw [one_mul, Nat.primeFactors_mul (by decide) (by decide),
    show (8 : ℕ) = 2 ^ 3 by rfl, show (9 : ℕ) = 3 ^ 2 by rfl,
    Nat.primeFactors_prime_pow (by decide) Nat.prime_two,
    Nat.primeFactors_prime_pow (by decide) Nat.prime_three]
  norm_num"""

CATALOG: dict[str, dict[str, str | None]] = {
    "flt": {"title": "Fermat’s Last Theorem", "goal": FLT, "proof": None},
    "flt-expanded": {"title": "Fermat’s Last Theorem, expanded", "goal": FLT_EXPANDED, "proof": None},
    "abc": {"title": "abc conjecture", "goal": ABC, "proof": None},
    "flt3": {"title": "Fermat’s theorem for cubes", "goal": "FermatLastTheoremFor 3",
             "proof": "fermatLastTheoremThree"},
    "flt4": {"title": "Fermat’s theorem for fourth powers", "goal": "FermatLastTheoremFor 4",
             "proof": "fermatLastTheoremFour"},
    "abc-example": {"title": "abc example, 1 + 8 = 9", "goal": ABC_EXAMPLE, "proof": ABC_EXAMPLE_PROOF},
}


def resolve(source: str) -> str:
    """Expand a whole-input preset name. Leave arbitrary Lean terms untouched."""
    aliases = {"fermat's last theorem":"flt-expanded","fermat’s last theorem":"flt-expanded",
               "abc conjecture":"abc", "fermatlasttheorem":"flt", "abcconjecture":"abc"}
    k = source.strip().casefold()
    item = CATALOG.get(aliases.get(k,k))
    return item["goal"] if item else source


def statement(source: str, *, prelude="import Mathlib", timeout=None) -> str:
    """Check that a Lean goal is a proposition without searching for a proof."""
    from .frontend import check
    goal = resolve(source)
    check(goal, [], prelude, timeout)
    return goal

