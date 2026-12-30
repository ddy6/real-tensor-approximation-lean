import ATG.Shared.HeadSpec

/-! Projecting the crossed term and completing the square in each input column. -/
namespace ATG.Shared
open Matrix Head
noncomputable section

private theorem projected_score (f : HeadData) (hX : f.Xᵀ * f.X = 1) (Y : Big) :
    let U := f.Xᵀ * Y
    score ((1 - f.P) * Y) = score Y + (trace (Uᵀ * U) - 2 * trace (f.X * U)) := by
  intro U
  have hs : f.Pᵀ = f.P := by simp [HeadData.P]
  have hp : f.P * f.P = f.P := by
    rw [HeadData.P, Matrix.mul_assoc, ← Matrix.mul_assoc f.Xᵀ, hX, Matrix.one_mul]
  have he := energy_split hs hp Y
  have ht : energy (f.P * Y) = trace (Uᵀ * U) := by
    rw [energy_projection hs hp]
    simp only [U, HeadData.P, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hl : trace ((1 - f.P) * Y) = trace Y - trace (f.X * U) := by
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, HeadData.P, Matrix.mul_assoc]
  unfold score
  linarith only [he, ht, hl]

private theorem cross_score (f : HeadData) (hab : f.a^2 + f.b^2 = 1) (E : Three) :
    score (cross f.dx E) = 1 - ∑ i : I, norm2 (f.dx *ᵥ unit i - Eᵀ i) := by
  have hd : energy f.dx = 1 := by
    simpa [energy_entries, HeadData.dx, D, Fin.sum_univ_three] using hab
  have he : energy (cross f.dx E) = energy E := by
    rw [energy, cross_transpose, cross_mul_cross, trace_kronecker]
    change energy E * energy f.dx = _
    rw [hd, mul_one]
  have ht : trace (cross f.dx E) = trace (f.dxᵀ * E) := by
    rw [show f.dxᵀ = f.dx from diagonal_transpose _]
    simp only [trace, diag_apply, cross, of_apply, Fintype.sum_prod_type, mul_apply]
  have hc : energy (f.dx - E) = ∑ i : I, norm2 (f.dx *ᵥ unit i - Eᵀ i) := by
    simp only [energy, trace, diag_apply, mul_apply, transpose_apply, sub_apply, norm2,
      dotProduct, unit, mulVec_single_one, Pi.sub_apply, col_apply]
  rw [score, he, ht, ← hc, energy_sub, hd]
  ring

/-- The third slot vanishes for the crossed matrix because the last column of D is zero. -/
private def retained (U : Matrix J Grid ℝ) (i : I) : Four → ℝ :=
  fun kj => U kj.1 (i,kj.2.castSucc)

private theorem projected_squares (f : HeadData) (U : Matrix J Grid ℝ)
    (hz : ∀ k i, U k (i,2) = 0) :
    trace (Uᵀ * U) - 2 * trace (f.X * U) =
      (∑ i : I, norm2 (f.V i - retained U i)) - f.S.trace := by
  simp only [HeadData.S, trace, diag_apply, mul_apply, transpose_apply,
    Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [norm2, dotProduct, Pi.sub_apply, retained, HeadData.V, of_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
    show (1 : J).castSucc = (1 : I) from rfl, Fin.castSucc_zero, hz]
  ring

/-- The missed skew direction lets the diagonal factor act on the column of E. -/
private theorem retained_cross (f : HeadData)
    (hmiss : ∀ k : J, f.a * f.X (0,1) k = f.b * f.X (1,0) k)
    (E : Three) (i : I) :
    retained (f.Xᵀ * cross f.dx E) i =
      f.Vᵀ *ᵥ (f.dx *ᵥ Eᵀ i) + E 2 i • f.m := by
  funext ⟨k,j⟩
  fin_cases j <;>
    simp [retained, mul_apply, cross, HeadData.dx, D, HeadData.V, HeadData.m,
      mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
      show (1 : J).castSucc = (1 : I) from rfl]
  · linear_combination E 1 i * hmiss k
  · linear_combination -E 0 i * hmiss k

private theorem column_residual (f : HeadData) (hf : f.Good) (E : Three) (i : I) :
    let y := f.dx *ᵥ unit i - Eᵀ i
    f.V i - retained (f.Xᵀ * cross f.dx E) i =
      f.Vᵀ *ᵥ (f.tx *ᵥ unit i + f.dx *ᵥ y) + y 2 • f.m := by
  intro y
  have hK : f.dx * f.dx = weight (f.b^2) := by
    rw [HeadData.dx, D, diagonal_mul_diagonal, weight]
    congr 1
    funext j
    fin_cases j <;> simp [sq]
    linarith only [hf.2.2.1]
  have hx : f.tx *ᵥ unit i + f.dx *ᵥ y = unit i - f.dx *ᵥ Eᵀ i := by
    unfold y
    rw [HeadData.tx, ← hK, sub_mulVec, one_mulVec, mulVec_sub, mulVec_mulVec]
    abel
  have hz : y 2 = - E 2 i := by simp [y, HeadData.dx, D, mulVec_diagonal]
  have hu : f.Vᵀ *ᵥ unit i = f.V i := by rw [unit, mulVec_single_one]; rfl
  rw [hx, hz, mulVec_sub, hu, neg_smul, retained_cross f hf.2.2.2.2]
  abel

theorem score_expansion : ScoreExpansion := by
  intro f hf E
  have hz (k : J) (i : I) : (f.Xᵀ * cross f.dx E) k (i,2) = 0 := by
    simp [mul_apply, cross, HeadData.dx, D, Fintype.sum_prod_type, Fin.sum_univ_three]
  rw [projected_score f hf.2.2.2.1, cross_score f hf.2.2.1, projected_squares f _ hz]
  simp only [column_residual f hf, HeadData.value, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring

end
end ATG.Shared
