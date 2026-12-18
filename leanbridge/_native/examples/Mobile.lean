import Mathlib

-- triangle

example : (
∃ x y : ℕ, x^2 + y^2 = 25 ∧
  0 < x ∧ x < y
) :=
  ⟨3, 4, by decide⟩

-- flt

#check ((
FermatLastTheorem
) : Prop)

-- flt-expanded

#check ((
∀ n : ℕ, 3 ≤ n → ∀ a b c : ℕ,
  a ≠ 0 → b ≠ 0 → c ≠ 0 → a ^ n + b ^ n ≠ c ^ n
) : Prop)

-- abc

#check ((
∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    Nat.Coprime a b → a + b = c →
    (c : ℝ) ≤ K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε)
) : Prop)

-- flt3

example : (
FermatLastTheoremFor 3
) :=
  fermatLastTheoremThree

-- flt4

example : (
FermatLastTheoremFor 4
) :=
  fermatLastTheoremFour

-- abc-example

example : (
(1 : ℕ) + 8 = 9 ∧ Nat.Coprime 1 8 ∧
  (∏ p ∈ (1 * 8 * 9 : ℕ).primeFactors, p) = 6
) :=
  by
    refine ⟨rfl, by decide, ?_⟩
    rw [one_mul, Nat.primeFactors_mul (by decide) (by decide),
      show (8 : ℕ) = 2 ^ 3 by rfl, show (9 : ℕ) = 3 ^ 2 by rfl,
      Nat.primeFactors_prime_pow (by decide) Nat.prime_two,
      Nat.primeFactors_prime_pow (by decide) Nat.prime_three]
    norm_num

-- squares

example : (
∃ x y : ℕ, x^2 + y^2 = 65 ∧ x < y
) :=
  ⟨4, 7, by decide⟩

-- product

example : (
∃ a b : ℕ, 1 < a ∧ a ≤ b ∧ a * b = 221
) :=
  ⟨13, 17, by decide⟩

-- square

example : (
∀ x y : ℝ, (x+y)^2 = x^2 + 2*x*y + y^2
) :=
  by intros; ring

-- prime

example : (
Nat.Prime 2
) :=
  Nat.prime_two

-- ce

#check ((
∃ a b c n : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 3 ≤ n ∧
  a ^ n + b ^ n = c ^ n
) : Prop)

example : (¬ FermatLastTheorem) ↔ (
∃ a b c n : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 3 ≤ n ∧
  a ^ n + b ^ n = c ^ n
) := by
  constructor
  · intro h
    unfold FermatLastTheorem FermatLastTheoremFor FermatLastTheoremWith at h
    push_neg at h
    obtain ⟨n, hn, a, b, c, ha, hb, hc, he⟩ := h
    exact ⟨a, b, c, n, Nat.pos_of_ne_zero ha, Nat.pos_of_ne_zero hb,
      Nat.pos_of_ne_zero hc, hn, he⟩
  · rintro ⟨a, b, c, n, ha, hb, hc, hn, he⟩ h
    exact h n hn a b c (Nat.ne_of_gt ha) (Nat.ne_of_gt hb) (Nat.ne_of_gt hc) he
