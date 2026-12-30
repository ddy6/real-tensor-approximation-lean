import ATG.Shared.HeadColumn

/-! The scalar Schur complement form of (C). Index 0 is the first column. -/
namespace ATG.Head
open Matrix

/-- Clearing the denominator gives an identity valid even at a zero pivot. -/
theorem column_iff_cross_mul {l s : ℝ} {W : Three} (hw : W.IsHermitian) :
    (let R := cap l - W
     (R * R) 0 0 ≤ (1+l+2-W.trace+s) * R 0 0) ↔
    W 0 1 ^ 2 + W 0 2 ^ 2 ≤ (2+s-(W 1 1 + W 2 2)) * (1+l-W 0 0) := by
  have ht : Wᵀ = W := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hw.eq
  have hsym (i : Fin 3) : W i 0 = W 0 i := congrFun (congrFun ht 0) i
  simp [Matrix.mul_apply, Fin.sum_univ_succ, trace_fin_three, cap, weight,
    two_smul, hsym 1, hsym 2]
  constructor <;> intro h <;> linarith only [h]

/-- For a positive pivot, (C) is precisely the updated trace bound. -/
theorem column_iff_schur {l s : ℝ} {W : Three} (hw : W.IsHermitian)
    (hd : 0 < 1+l-W 0 0) :
    (let R := cap l - W
     (R * R) 0 0 ≤ (1+l+2-W.trace+s) * R 0 0) ↔
    W 1 1 + W 2 2 + (W 0 1 ^ 2 + W 0 2 ^ 2) / (1+l-W 0 0) ≤ 2+s := by
  rw [column_iff_cross_mul hw, ← div_le_iff₀ hd, le_sub_iff_add_le']

private theorem cap_pivot (l : ℝ) (W : Three) :
    (cap l - W) 0 0 = 1+l-W 0 0 := by
  simp [cap, weight, two_smul]

/-- At a zero pivot the principal minors suffice, with no division or limit. -/
theorem column_of_zero_pivot {l : ℝ} {W : Three} (hc : (cap l - W).PosSemidef)
    (hd : 1+l-W 0 0 = 0) (s : ℝ) :
    let R := cap l - W
    (R * R) 0 0 ≤ (1+l+2-W.trace+s) * R 0 0 := by
  have hz := (cap_pivot l W).trans hd
  dsimp only
  rw [hz, mul_zero, Matrix.mul_apply]
  apply Finset.sum_nonpos
  intro i _
  rw [Matrix.sub_apply] at hz
  simpa [det_fin_two, hz] using (hc.submatrix ![(0 : Fin 3), i]).det_nonneg

/-- It suffices to prove the rational inequality when the pivot is positive. -/
theorem trace_le_of_column_schur {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1/2)
    {W : Three} (hw : W.PosSemidef) (hc : (cap l - W).PosSemidef)
    (ht : W.trace ≤ 2) {s : ℝ} (hs : 0 ≤ s)
    (h : 0 < 1+l-W 0 0 →
      W 1 1 + W 2 2 + (W 0 1 ^ 2 + W 0 2 ^ 2) / (1+l-W 0 0) ≤ 2+s) :
    trace (response l W) ≤ 2+s := by
  apply trace_le_of_column hl hl' hw hc ht hs
  have hd : 0 ≤ (cap l - W) 0 0 := by simpa using hc.2 (Pi.single (0 : Fin 3) 1)
  rw [cap_pivot] at hd
  rcases hd.eq_or_lt with hz | hp
  · exact column_of_zero_pivot hc hz.symm s
  · exact (column_iff_schur hw.1 hp).mpr (h hp)

end ATG.Head
