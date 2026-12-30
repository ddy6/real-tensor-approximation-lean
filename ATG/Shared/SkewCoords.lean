import ATG.Shared.ReductionSpec

/-! Orthogonal coordinates for the two columns of a weighted skew plane. -/
namespace ATG.Shared
open Matrix Head Compression
noncomputable section

/-- Complete the two given columns by their cross product. -/
private theorem complete_pair (u v : Vec) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (huv : u ⬝ᵥ v = 0) :
    ∃ Q : Three, Qᵀ * Q = 1 ∧ Q *ᵥ unit 0 = u ∧ Q *ᵥ unit 1 = v := by
  let w : Vec := ![u 1*v 2-u 2*v 1, u 2*v 0-u 0*v 2, u 0*v 1-u 1*v 0]
  have huw : u ⬝ᵥ w = 0 := by simp [w, dotProduct, Fin.sum_univ_three]; ring
  have hvw : v ⬝ᵥ w = 0 := by simp [w, dotProduct, Fin.sum_univ_three]; ring
  have hw : w ⬝ᵥ w = 1 := by
    calc
      _ = (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v)^2 := by
        simp [w, dotProduct, Fin.sum_univ_three]
        ring
      _ = 1 := by rw [hu, hv, huv]; norm_num
  let Q : Three := Matrix.of fun i j => ![u,v,w] j i
  refine ⟨Q, ?_, ?_, ?_⟩
  · have hvu := (dotProduct_comm v u).trans huv
    have hwu := (dotProduct_comm w u).trans huw
    have hwv := (dotProduct_comm w v).trans hvw
    ext i j
    change ![u,v,w] i ⬝ᵥ ![u,v,w] j = (1 : Three) i j
    fin_cases i <;> fin_cases j <;>
      simp [hu, hv, hw, huv, hvu, huw, hwu, hvw, hwv]
  · rw [unit, mulVec_single_one]; rfl
  · rw [unit, mulVec_single_one]; rfl

private theorem weighted_pos (c u : Vec) (hc : ∀ i, 0 < c i) (hu : u ⬝ᵥ u = 1) :
    0 < (diagonal c *ᵥ u) ⬝ᵥ (diagonal c *ᵥ u) := by
  have hn : diagonal c *ᵥ u ≠ 0 := by
    intro hz
    have h : u = 0 := by
      funext i
      have hi := congrFun hz i
      rw [mulVec_diagonal, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left (hc i).ne'
    rw [h, zero_dotProduct] at hu
    exact zero_ne_one hu
  exact lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    (Ne.symm (mt dotProduct_self_eq_zero.mp hn))

private theorem normalized (u : Vec) (r : ℝ) (hr : 0 < r) (hs : r^2 = u ⬝ᵥ u) :
    (r⁻¹ • u) ⬝ᵥ (r⁻¹ • u) = 1 := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hs,
    ← mul_assoc, ← sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hr.ne')]

private theorem cut_pair :
    cut = vecMulVec (unit 0) (unit 0) + vecMulVec (unit 1) (unit 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cut, unit, vecMulVec]

private theorem cut_form (U C V : Three) (x y : Vec) (A B : ℝ)
    (hV₀ : V *ᵥ unit 0 = y) (hV₁ : V *ᵥ unit 1 = x)
    (hy : Uᵀ *ᵥ (C *ᵥ y) = A • unit 0) (hx : Uᵀ *ᵥ (C *ᵥ x) = B • unit 1) :
    Uᵀ * C * V * cut = D A B := by
  rw [cut_pair, Matrix.mul_add, mul_vecMulVec, mul_vecMulVec,
    ← mulVec_mulVec, hV₀, ← mulVec_mulVec, hy, ← mulVec_mulVec, hV₁, ← mulVec_mulVec, hx]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, unit, vecMulVec]

private theorem skew_form (U C V : Three) (x y : Vec) (A B : ℝ)
    (hV : Vᵀ * V = 1) (hV₀ : V *ᵥ unit 0 = y) (hV₁ : V *ᵥ unit 1 = x)
    (hy : Uᵀ *ᵥ (C *ᵥ y) = A • unit 0) (hx : Uᵀ *ᵥ (C *ᵥ x) = B • unit 1) :
    Uᵀ * (C * (vecMulVec y x - vecMulVec x y)) * V = skew A B := by
  have h₀ : y ᵥ* V = unit 0 := by rw [← mulVec_transpose, ← hV₀, mulVec_mulVec, hV, one_mulVec]
  have h₁ : x ᵥ* V = unit 1 := by rw [← mulVec_transpose, ← hV₁, mulVec_mulVec, hV, one_mulVec]
  simp only [Matrix.mul_sub, Matrix.sub_mul, mul_vecMulVec, vecMulVec_mul, hy, hx, h₀, h₁]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew, unit, vecMulVec]

private theorem column_coord (U : Three) (i : I) (z : Vec) (r : ℝ) (hr : 0 < r)
    (hU : Uᵀ * U = 1) (hz : U *ᵥ unit i = r⁻¹ • z) :
    Uᵀ *ᵥ z = r • unit i := by
  have he : r • (U *ᵥ unit i) = z := by rw [hz, smul_inv_smul₀ hr.ne']
  rw [← he, mulVec_smul, mulVec_mulVec, hU, one_mulVec]

/-- Order the columns of the skew plane by their weighted lengths, then
normalize the lengths by a single common scale to obtain the head. -/
theorem skew_coords : SkewCoords := by
  intro c H hc hs hn
  obtain ⟨x,y,β,hx,hy,hxy,hxy',hle,hH⟩ := skew_basis c H hs hn
  have hβ : β ≠ 0 := by
    intro hz
    rw [hH, hz, zero_smul, Matrix.mul_zero, energy, Matrix.mul_zero, trace_zero] at hn
    exact zero_ne_one hn
  obtain ⟨V,hV,hV₀,hV₁⟩ := complete_pair y x hy hx ((dotProduct_comm y x).trans hxy)
  let Y := diagonal c *ᵥ y
  let X := diagonal c *ᵥ x
  let A := Real.sqrt (Y ⬝ᵥ Y)
  let B := Real.sqrt (X ⬝ᵥ X)
  have hY : 0 < Y ⬝ᵥ Y := weighted_pos c y hc hy
  have hX : 0 < X ⬝ᵥ X := weighted_pos c x hc hx
  have hA : 0 < A := Real.sqrt_pos.mpr hY
  have hB : 0 < B := Real.sqrt_pos.mpr hX
  have hBA : B ≤ A := Real.sqrt_le_sqrt hle
  have hYX : (A⁻¹ • Y) ⬝ᵥ (B⁻¹ • X) = 0 := by
    have h : Y ⬝ᵥ X = 0 := (dotProduct_comm Y X).trans hxy'
    rw [smul_dotProduct, dotProduct_smul, h, smul_zero, smul_zero]
  obtain ⟨U,hU,hU₀,hU₁⟩ := complete_pair _ _
    (normalized Y A hA (Real.sq_sqrt hY.le)) (normalized X B hB (Real.sq_sqrt hX.le)) hYX
  have hy' := column_coord U 0 Y A hA hU hU₀
  have hx' := column_coord U 1 X B hB hU hU₁
  let d := Real.sqrt (A^2+B^2)
  have hd₂ : 0 < A^2+B^2 := by positivity
  have hd : 0 < d := Real.sqrt_pos.mpr hd₂
  have ha : d * (A/d) = A := mul_div_cancel₀ _ hd.ne'
  have hb : d * (B/d) = B := mul_div_cancel₀ _ hd.ne'
  refine ⟨U,V,A/d,B/d,d,β*d,hU,hV,div_pos hB hd,div_le_div_of_nonneg_right hBA hd.le,
    ?_, mul_ne_zero hβ hd.ne', ?_, ?_⟩
  · rw [div_pow, div_pow, ← add_div, show d^2 = A^2+B^2 from Real.sq_sqrt hd₂.le,
      div_self hd₂.ne']
  · rw [cut_form U (diagonal c) V x y A B hV₀ hV₁ hy' hx']
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, ha, hb]
  · rw [hH, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      skew_form U (diagonal c) V x y A B hV hV₀ hV₁ hy' hx', MulAction.mul_smul]
    apply congrArg (fun M : Three => β • M)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [skew, ha, hb]

end
end ATG.Shared
