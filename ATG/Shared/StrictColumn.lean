import ATG.Shared.ColumnSchur

/-! Equality in the column bound forces both trace bounds to be sharp. -/
namespace ATG.Shared
open Matrix Head

/-- The coefficient of the loss is positive, even when the first pivot vanishes. -/
private theorem loss_coeff_pos {l : ℝ} {W : Three} (hl : 0 < l) (h1 : l < 1)
    (hc : (cap l - W).PosSemidef) :
    0 < (1+l) * (gram l W).det - (1-2*l)*(cap l - W) 0 0 := by
  let R := cap l - W
  have h₀ : 0 ≤ R 0 0 := by simpa [R] using hc.2 (Pi.single (0 : Fin 3) 1)
  have h₁ : 0 ≤ R 1 1 := by simpa [R] using hc.2 (Pi.single (1 : Fin 3) 1)
  have h₂ : 0 ≤ corner R := by
    simpa [R, det_fin_two, corner] using (hc.submatrix ![(0 : Fin 3),1]).det_nonneg
  have hb := sub_pos.mpr h1
  have hb' : 0 < 2-l := by linarith only [h1]
  rw [gram_det]
  change 0 < (1+l) * ((1-l)*l*corner R + (1-l)^3*R 0 0 + l^3*R 1 1 +
    (1-l)^2*l^2) - (1-2*l)*R 0 0
  have hn : 0 < (1+l)*((1-l)*l*corner R+l^3*R 1 1+(1-l)^2*l^2)+
      l^3*(2-l)*R 0 0 := by positivity
  linarith only [hn]

theorem column_saturation {l s : ℝ} {W : Three} (hl : 0 < l) (hl' : l ≤ 1/2)
    (hw : W.PosSemidef) (hc : (cap l - W).PosSemidef)
    (ht : W.trace ≤ 2) (hs : 0 ≤ s)
    (h : let R := cap l - W
         (R*R) 0 0 ≤ (1+l+2-W.trace+s)*R 0 0)
    (he : 2+s ≤ trace (response l W)) : s = 0 ∧ W.trace = 2 := by
  have h1 : l < 1 := by linarith only [hl']
  have hm := gram_pos hl h1 hc
  have hd := loss_coeff_pos hl h1 hc
  have ha : 0 ≤ 1-2*l := by linarith only [hl']
  have hco : 0 ≤ corner W := by
    simpa [det_fin_two, corner] using (hw.submatrix ![(0 : Fin 3),1]).det_nonneg
  have hR := hc.det_nonneg
  have hW := hw.det_nonneg
  have htr := sub_nonneg.mpr ht
  have hcol := sub_nonneg.mpr h
  have hzero : (1+l) * (gram l W).det * (2+s - trace (response l W)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr he)
  rw [column_identity hl h1 hw hc s] at hzero
  constructor
  · apply le_antisymm _ hs
    by_contra! hp
    exact (not_lt_of_ge hzero) (by positivity)
  · apply le_antisymm ht
    by_contra! hp
    have hp' := sub_pos.mpr hp
    exact (not_lt_of_ge hzero) (by positivity)

end ATG.Shared
