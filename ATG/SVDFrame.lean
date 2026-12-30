import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Orthogonal completion of normalized columns, including the zero singular space. -/

namespace ATG
open Matrix
open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A diagonal Gram matrix allows all columns to be represented by their lengths
times a single orthonormal basis. There is no division by a zero length. -/
theorem orthogonal_frame (M : Matrix ι ι ℝ) (d : ι → ℝ)
    (hM : Mᵀ * M = diagonal d) :
    ∃ (U : Matrix ι ι ℝ) (c : ι → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ (∀ i, 0 ≤ c i) ∧ M = U * diagonal c := by
  let f (i : ι) : EuclideanSpace ℝ ι := WithLp.toLp 2 (M.col i)
  have hf (i j : ι) (hne : i ≠ j) : ⟪f i, f j⟫_ℝ = 0 := by
    have h := congrArg (fun A : Matrix ι ι ℝ => A j i) hM
    simpa [f, EuclideanSpace.inner_toLp_toLp, dotProduct, Matrix.mul_apply,
      diagonal_apply, Ne.symm hne, Matrix.col] using h
  let s : Set ι := {i | f i ≠ 0}
  let g (i : ι) := ‖f i‖⁻¹ • f i
  have hg : Orthonormal ℝ (s.restrict g) := by
    constructor
    · intro i
      change ‖‖f i.val‖⁻¹ • f i.val‖ = 1
      have hi : ‖f i.val‖ ≠ 0 := norm_ne_zero_iff.mpr i.property
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ hi]
    · intro i j hij
      change ⟪‖f i.val‖⁻¹ • f i.val, ‖f j.val‖⁻¹ • f j.val⟫_ℝ = 0
      rw [real_inner_smul_left, real_inner_smul_right,
          hf _ _ (fun h => hij (Subtype.ext h)), mul_zero, mul_zero]
  obtain ⟨b,hb⟩ := hg.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  let U := (EuclideanSpace.basisFun ι ℝ).toBasis.toMatrix b.toBasis
  have hu : Uᵀ * U = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (EuclideanSpace.basisFun ι ℝ).toMatrix_orthonormalBasis_conjTranspose_mul_self b
  refine ⟨U, fun i => ‖f i‖, hu, Matrix.mul_eq_one_comm.mp hu, fun i => norm_nonneg _, ?_⟩
  have hcol (j : ι) : f j = ‖f j‖ • b j := by
    by_cases hz : f j = 0
    · simp [hz]
    · rw [hb j hz]
      unfold g
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]
  ext i j
  rw [Matrix.mul_diagonal, mul_comm]
  exact congrArg (fun y : EuclideanSpace ℝ ι => y i) (hcol j)

end ATG
