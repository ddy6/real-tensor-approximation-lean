import ATG.Sextic

/-! Determinants for the normalized, conditioned head. The coordinate
identities apply to any real symmetric matrix of order three. -/
namespace ATG.Head
open Matrix
noncomputable section
abbrev Three := Matrix (Fin 3) (Fin 3) ℝ

def weight (l : ℝ) : Three := diagonal ![1-l, l, 0]
def cap (l : ℝ) : Three := 2 • (1 : Three) - weight l
def gram (l : ℝ) (W : Three) : Three := 1 - weight l * W
def response (l : ℝ) (W : Three) : Three :=
  (1-weight l) * W * (gram l W)⁻¹ * (1-weight l)
def corner (W : Three) : ℝ := W 0 0 * W 1 1 - W 0 1 * W 1 0
def gap (W : Three) (i : Fin 3) (k : ℝ) : ℝ :=
  W i i * (W 2 2 - k) - W i 2 * W 2 i

private theorem trans (W : Three) (hs : Wᵀ = W) (i j : Fin 3) : W i j = W j i :=
  (congrFun (congrFun hs j) i)

theorem gram_det (l : ℝ) (W : Three) :
    (gram l W).det =
    (1-l)*l*corner (cap l - W) + (1-l)^3*(cap l - W) 0 0 +
      l^3*(cap l - W) 1 1 + (1-l)^2*l^2 := by
  simp [gram, cap, weight, corner, det_fin_three, diagonal_mul, two_smul]
  ring

theorem gram_pos {l : ℝ} (hl : 0 < l) (hl' : l < 1)
    {W : Three} (hc : (cap l - W).PosSemidef) : 0 < (gram l W).det := by
  have hd (i : Fin 3) : 0 ≤ (cap l - W) i i := by
    simpa using hc.2 (Pi.single i 1)
  have hco : 0 ≤ corner (cap l - W) := by
    have h := (hc.submatrix ![(0 : Fin 3),1]).det_nonneg
    simpa [det_fin_two, corner] using h
  rw [gram_det]
  have hh := sub_pos.mpr hl'
  have h₀ := hd 0
  have h₁ := hd 1
  positivity

private theorem mul_response (l : ℝ) (W : Three) (hm : 0 < (gram l W).det) :
    (gram l W).det * trace (response l W) =
      trace ((1-weight l) * W * (gram l W).adjugate * (1-weight l)) := by
  unfold response
  rw [inv_def, Ring.inverse_eq_inv, Matrix.mul_smul, Matrix.smul_mul,
    trace_smul, smul_eq_mul, mul_inv_cancel_left₀ hm.ne']

set_option maxHeartbeats 1400000 in
theorem determinant_identity (l t : ℝ) (W : Three) (hs : Wᵀ = W)
    (hm : 0 < (gram l W).det) :
    (gram l W).det * (2 - trace (response l W)) =
      t * (cap l - W).det + (t - (1-l)*l) * W.det +
      (1 - t*(1+l)*(2-l)) * (2-W.trace) +
      (1-(1-l)*l-2*t) * corner W +
      (1-l-t*(2-l)) * gap W 0 (1-l) + (l-t*(1+l)) * gap W 1 l := by
  rw [mul_sub, mul_response l W hm]
  simp [gram, cap, weight, corner, gap, det_fin_three, adjugate_fin_three,
    trace_fin_three, Matrix.mul_apply, Fin.sum_univ_succ,
    Matrix.one_apply, diagonal_apply, two_smul, trans W hs 1 0, trans W hs 2 0,
    trans W hs 2 1]
  ring
/-- Polynomial version with just one signed minor when l ≤ 1/2. -/
theorem one_minor {l : ℝ} (hl : 0 < l) (hl' : l < 1)
    {W : Three} (hw : W.PosSemidef) (hc : (cap l - W).PosSemidef) :
    (1+l) * (gram l W).det * (2 - trace (response l W)) =
      l * (cap l - W).det + l^3 * W.det +
      ((1+l)*(1-l)^2) * (2-W.trace) + (1-2*l+l^3) * corner W +
      (1-2*l) * gap W 0 (1-l) := by
  have hs : Wᵀ = W := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hw.1.eq
  have h := determinant_identity l (l/(1+l)) W hs (gram_pos hl hl' hc)
  rw [mul_assoc, h]
  have h1 : 0 < 1+l := by positivity
  field_simp
  ring

theorem trace_le_of_minor {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1/2)
    {W : Three} (hw : W.PosSemidef) (hc : (cap l - W).PosSemidef)
    (ht : W.trace ≤ 2) {s : ℝ}
    (hg : 0 ≤ (1-2*l) * gap W 0 (1-l) + (1+l) * (gram l W).det * s) :
    trace (response l W) ≤ 2+s := by
  have h1 : l < 1 := by linarith only [hl']
  have hm := gram_pos hl h1 hc
  have hd := one_minor hl h1 hw hc
  have hco : 0 ≤ corner W := by
    have h := (hw.submatrix ![(0 : Fin 3),1]).det_nonneg
    simpa [det_fin_two, corner] using h
  have hj := hc.det_nonneg
  have hW := hw.det_nonneg
  have htr := sub_nonneg.mpr ht
  have h2 : 0 ≤ 1-2*l := by linarith only [hl']
  have h3 : 0 ≤ (1-2*l+l^3) * corner W :=
    mul_nonneg (add_nonneg h2 (by positivity)) hco
  have h4 : 0 ≤ l * (cap l - W).det + l^3 * W.det +
      ((1+l)*(1-l)^2) * (2-W.trace) := by positivity
  apply le_of_mul_le_mul_left _ (show 0 < (1+l) * (gram l W).det by positivity)
  linarith only [hd, hg, h3, h4]

/-- For equal compressed singular values the signed term vanishes. -/
theorem balanced_trace {W : Three} (hw : W.PosSemidef)
    (hc : (cap (1/2) - W).PosSemidef) (ht : W.trace ≤ 2) :
    trace (response (1/2) W) ≤ 2 := by
  simpa using trace_le_of_minor (l := 1/2) (s := 0) (by norm_num)
    le_rfl hw hc ht (by norm_num)

end
end ATG.Head
