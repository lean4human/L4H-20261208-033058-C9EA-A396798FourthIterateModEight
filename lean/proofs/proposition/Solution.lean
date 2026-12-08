-- trureturing-ref: 2c59c13aa5f9f7bccf16b802de9a1d3fc22cc71f
import Target
import D5.S1.Recurrence.Residue.IterateProductFourFiveFourthModEight

open PowerSeries
open D5.S1.Recurrence.Invariants.CompositionalIterateCongruence (Agree agree_subst iterate)
open D5.S1.Recurrence.Residue.IterateProductFourFiveEighthModEight (generatingSeries)

private theorem a396798_iterate_constant (F : PowerSeries ℤ) (hF : constantCoeff F = 0)
    (k : ℕ) : constantCoeff (iterate F k) = 0 := by
  induction k with
  | zero => exact constantCoeff_X
  | succ k ih => exact constantCoeff_subst_eq_zero hF _ ih

private theorem a396798_iterate_agree {d : ℕ} {F G : PowerSeries ℤ}
    (hF : constantCoeff F = 0) (hG : constantCoeff G = 0) (h : Agree d F G)
    (k : ℕ) : Agree d (iterate F k) (iterate G k) := by
  induction k with
  | zero => intro n hn; rfl
  | succ k ih => exact agree_subst hF hG ih h

private theorem a396798_step_contract {d : ℕ} {F G : PowerSeries ℤ}
    (hF : constantCoeff F = 0) (hG : constantCoeff G = 0)
    (h : (X : PowerSeries ℤ) ^ d ∣ F - G) :
    (X : PowerSeries ℤ) ^ (d + 1) ∣
      (X + iterate F 4 * iterate F 5) - (X + iterate G 4 * iterate G 5) := by
  have hAgree : Agree d F G := by
    simpa only [Agree, X_pow_dvd_iff, map_sub, sub_eq_zero] using h
  have hDiff (k : ℕ) : (X : PowerSeries ℤ) ^ d ∣ iterate F k - iterate G k := by
    simpa only [Agree, X_pow_dvd_iff, map_sub, sub_eq_zero] using
      a396798_iterate_agree hF hG hAgree k
  have first := mul_dvd_mul (hDiff 4) (X_dvd_iff.mpr (a396798_iterate_constant F hF 5))
  have second := mul_dvd_mul (hDiff 5) (X_dvd_iff.mpr (a396798_iterate_constant G hG 4))
  rw [← pow_succ] at first second
  convert dvd_add first second using 1
  ring

private theorem a396798_eq_generatingSeries (A : PowerSeries ℤ)
    (hA0 : constantCoeff A = 0) (hA : A = X + iterate A 4 * iterate A 5) :
    A = generatingSeries := by
  let step : PowerSeries ℤ → PowerSeries ℤ := fun F => X + iterate F 4 * iterate F 5
  let approx : ℕ → PowerSeries ℤ := fun d => step^[d] 0
  have approx_succ (d : ℕ) : approx (d + 1) = step (approx d) :=
    Function.iterate_succ_apply' step d 0
  have approx_zero (d : ℕ) : constantCoeff (approx d) = 0 := by
    induction d with
    | zero => simp [approx]
    | succ d ih =>
      rw [approx_succ]
      simp only [step, map_add, constantCoeff_X, map_mul,
        a396798_iterate_constant _ ih, mul_zero, zero_add]
  have agree_approx (d : ℕ) : (X : PowerSeries ℤ) ^ d ∣ A - approx d := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [approx_succ]
      have h := a396798_step_contract hA0 (approx_zero d) ih
      change (X : PowerSeries ℤ) ^ (d + 1) ∣ step A - step (approx d) at h
      exact (show step A = A from hA.symm) ▸ h
  ext n
  have hn := X_pow_dvd_iff.mp (agree_approx (n + 1)) n (Nat.lt_succ_self n)
  simpa only [map_sub, sub_eq_zero, generatingSeries, coeff_mk, approx, step] using hn

theorem wishpool_solution : wishpool_target_prop := by
  intro A hA0 hA n hn
  change A = X + iterate A 4 * iterate A 5 at hA
  change (8 : ℤ) ∣ coeff n (iterate A 4)
  rw [a396798_eq_generatingSeries A hA0 hA]
  exact D5.S1.Recurrence.Residue.IterateProductFourFiveFourthModEight.result n hn
