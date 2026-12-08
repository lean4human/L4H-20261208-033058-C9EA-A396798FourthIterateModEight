import Mathlib.RingTheory.PowerSeries.Substitution

open PowerSeries

/-- Compositional iteration on a series with vanishing degree-zero coefficient, starting from X. -/
noncomputable def a396798Iterate (A : PowerSeries ℤ) : ℕ → PowerSeries ℤ
  | 0 => X
  | k + 1 => (a396798Iterate A k).subst A

/-- The fourth conjecture of OEIS A396798. The product in the source equation is
ordinary formal power-series multiplication. -/
def wishpool_target_prop : Prop :=
  ∀ (A : PowerSeries ℤ), constantCoeff A = 0 →
    A = X + a396798Iterate A 4 * a396798Iterate A 5 →
    ∀ n : ℕ, 2 < n → (8 : ℤ) ∣ coeff n (a396798Iterate A 4)
