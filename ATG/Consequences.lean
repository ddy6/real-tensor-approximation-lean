import ATG.Scalar
import Mathlib.Data.Real.Sqrt

/-! Final real inequalities for the skew test and the large-budget envelope.
The input estimates in these statements are analytic steps in the notes. -/
namespace ATG
noncomputable section

/-- A rational lower certificate for the joint loss. Setting
u = √((1 + b²) δ) and v = √((1 + b²) L) gives the intended application. -/
theorem skew_loss {u v b : ℝ}
    (h₁ : 1 - b ≤ u) (h₂ : 1 + b^2 ≤ u + v) :
    (57480775/100000000 : ℝ) * (1+b^2) ≤ u^2+v^2 := by
  let a : ℝ := 6389/10000
  let c : ℝ := 3611/10000 + (3611/10000)^2
  let r : ℝ := 57480775/100000000
  have hc : 0 ≤ c := by unfold c; norm_num
  have ha : 0 ≤ a-c := by unfold a c; norm_num
  have hq : 0 < 2*c-r := by unfold c r; norm_num
  have hl : 0 ≤ (2*c-r) * (2*a-a^2-c^2-r) - (a-c)^2 := by
    unfold a c r
    norm_num
  have hpoly : 0 ≤ (2*c-r)*b^2 - 2*(a-c)*b + (2*a-a^2-c^2-r) := by
    apply nonneg_of_mul_nonneg_right _ hq
    linarith only [hl, sq_nonneg ((2*c-r)*b - (a-c))]
  change r * (1+b^2) ≤ _
  linarith only [hpoly, sq_nonneg (u-a), sq_nonneg (v-c),
    mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hc]

theorem small_score {b δ L s : ℝ} (hs : s ≤ 7-δ-L)
    (hδ : 0 ≤ δ) (hL : 0 ≤ L)
    (h₁ : 1-b ≤ Real.sqrt (1+b^2) * Real.sqrt δ)
    (h₂ : Real.sqrt (1+b^2) ≤ Real.sqrt δ + Real.sqrt L) :
    s ≤ 642519225/100000000 := by
  have h : 0 < 1+b^2 := by positivity
  have ha := Real.sq_sqrt h.le
  have hsum : 1+b^2 ≤ Real.sqrt (1+b^2) * Real.sqrt δ +
      Real.sqrt (1+b^2) * Real.sqrt L := by
    linarith only [ha, mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg (1+b^2))]
  have hres := skew_loss h₁ hsum
  rw [mul_pow, mul_pow, ha, Real.sq_sqrt hδ, Real.sq_sqrt hL] at hres
  apply le_of_mul_le_mul_left _ h
  linarith only [hres, mul_le_mul_of_nonneg_left hs h.le]

/-- The large-budget envelope once the trace estimate has been established. -/
theorem triangular_envelope {m w s L : ℝ} (hm : 265 ≤ m) (hL : 0 ≤ L)
    (hs : s ≤ 2*m + w - L) (hw : w^2-w ≤ 2*m + 46*L) :
    s ≤ 2*m + (1+Real.sqrt (1+8*m))/2 := by
  have hp : 0 ≤ 1+8*m := by linarith
  have hroot := Real.sq_sqrt hp
  have hmin : 46 ≤ Real.sqrt (1+8*m) := by
    nlinarith only [hm, hroot, Real.sqrt_nonneg (1+8*m)]
  by_contra! hn
  have hgt : Real.sqrt (1+8*m) + 2*L < 2*w - 1 := by linarith only [hs, hn]
  have hsquare := pow_lt_pow_left₀ hgt
    (show 0 ≤ Real.sqrt (1+8*m) + 2*L by linarith) (by decide : (2:ℕ) ≠ 0)
  linarith only [hsquare, hroot, hw, mul_le_mul_of_nonneg_right hmin hL, sq_nonneg L]

end
end ATG
