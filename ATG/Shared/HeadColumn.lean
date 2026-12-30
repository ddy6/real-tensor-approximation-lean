import ATG.Shared.HeadDet

/-! A one-column sufficient condition for the normalized response.
The scalar s stands for tr S minus its largest eigenvalue. -/
namespace ATG.Head
open Matrix
noncomputable section

theorem column_identity {l : ℝ} (hl : 0 < l) (hl' : l < 1)
    {W : Three} (hw : W.PosSemidef) (hc : (cap l - W).PosSemidef) (s : ℝ) :
    let R := cap l - W
    (1+l) * (gram l W).det * (2+s - trace (response l W)) =
      l * R.det + l^3 * W.det + l^3 * corner W + (1+l)*l^2*(2-W.trace) +
      ((1+l) * (gram l W).det - (1-2*l)*R 0 0) * s +
      (1-2*l)*((1+l+2-W.trace+s) * R 0 0 - (R*R) 0 0) := by
  dsimp only
  rw [show 2+s - trace (response l W) = 2 - trace (response l W) + s by ring,
    mul_add, one_minor hl hl' hw hc]
  simp [gap, corner, Matrix.mul_apply, Fin.sum_univ_succ, trace_fin_three, cap, weight,
    two_smul]
  ring

theorem trace_le_of_column {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1/2)
    {W : Three} (hw : W.PosSemidef) (hc : (cap l - W).PosSemidef)
    (ht : W.trace ≤ 2) {s : ℝ} (hs : 0 ≤ s)
    (h : let R := cap l - W
         (R*R) 0 0 ≤ (1+l+2-W.trace+s)*R 0 0) :
    trace (response l W) ≤ 2+s := by
  let R := cap l - W
  have h1 : l < 1 := by linarith only [hl']
  have hm := gram_pos hl h1 hc
  have he := column_identity hl h1 hw hc s
  have ha : 0 ≤ 1-2*l := by linarith only [hl']
  have hc' (A : Three) (hp : A.PosSemidef) : 0 ≤ corner A := by
    simpa [det_fin_two, corner] using (hp.submatrix ![(0 : Fin 3),1]).det_nonneg
  have h₀ : 0 ≤ R 0 0 := by simpa [R] using hc.2 (Pi.single (0 : Fin 3) 1)
  have h₁ : 0 ≤ R 1 1 := by simpa [R] using hc.2 (Pi.single (1 : Fin 3) 1)
  have h₂ := hc' R hc
  have h₃ := hc' W hw
  have h₄ : 0 ≤ R.det := hc.det_nonneg
  have h₅ := hw.det_nonneg
  have h₆ := sub_nonneg.mpr ht
  have h₇ : 0 ≤ (1+l+2-W.trace+s) * R 0 0 - (R*R) 0 0 := sub_nonneg.mpr h
  have hd : 0 ≤ (1+l) * (gram l W).det - (1-2*l)*R 0 0 := by
    rw [gram_det]
    change 0 ≤ (1+l) * ((1-l)*l*corner R + (1-l)^3*R 0 0 + l^3*R 1 1 +
      (1-l)^2*l^2) - (1-2*l)*R 0 0
    have hb := sub_pos.mpr h1
    have hb' : 0 < 2-l := by linarith only [h1]
    have hn : 0 ≤ (1+l)*((1-l)*l*corner R+l^3*R 1 1+(1-l)^2*l^2)+
        l^3*(2-l)*R 0 0 := by positivity
    linarith only [hn]
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < (1+l) * (gram l W).det by positivity)
  rw [he]
  change 0 ≤ l * R.det + l^3 * W.det + l^3 * corner W + (1+l)*l^2*(2-W.trace) +
      ((1+l) * (gram l W).det - (1-2*l)*R 0 0) * s +
      (1-2*l)*((1+l+2-W.trace+s) * R 0 0 - (R*R) 0 0)
  positivity

end
end ATG.Head
