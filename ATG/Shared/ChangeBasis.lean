import ATG.Shared.ReductionSpec

/-! The same orthogonal change of grid coordinates acts on the crossed
operator, the projector and its missed vectors. -/
namespace ATG.Shared
open Matrix Head Compression
open scoped Kronecker

private theorem flat_change (U V Z : Three) :
    flat (Uᵀ * Z * V) = (U ⊗ₖ V)ᵀ *ᵥ flat Z := by
  rw [Matrix.mul_assoc]
  funext ⟨i,j⟩
  simp only [flat, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
    transpose_apply, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem change_basis : ChangeBasis := by
  intro P U V hp hu hv
  let K := U ⊗ₖ V
  have hk : Kᵀ * K = 1 := by
    change (Uᵀ ⊗ₖ Vᵀ) * (U ⊗ₖ V) = 1
    rw [← mul_kronecker_mul, hu, hv, one_kronecker_one]
  have hk' : K * Kᵀ = 1 := Matrix.mul_eq_one_comm.mp hk
  have cancel (X : Big) : K * (Kᵀ * X * K) = X * K := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hk', Matrix.one_mul]
  have product (X Y : Big) :
      (Kᵀ * X * K) * (Kᵀ * Y * K) = Kᵀ * (X * Y) * K := by
    rw [Matrix.mul_assoc (Kᵀ * X) K, cancel, ← Matrix.mul_assoc, Matrix.mul_assoc Kᵀ X Y]
  have tr (X : Big) : trace (Kᵀ * X * K) = trace X := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hk', Matrix.one_mul]
  change Projector (Kᵀ * P * K) 2 ∧ _ ∧ _
  refine ⟨⟨?_, ?_, (tr P).trans hp.2.2⟩, ?_, ?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, hp.1, Matrix.mul_assoc]
  · rw [product, hp.2.1]
  · intro C E
    have hc : Kᵀ * cross C E * K = cross (Uᵀ * C * V) (Vᵀ * E * U) := by
      change (Uᵀ ⊗ₖ Vᵀ) * cross C E * (U ⊗ₖ V) = _
      rw [kronecker_mul_cross, cross_mul_kronecker]
    have hcpl : Kᵀ * (1 - P) * K = 1 - changeP P U V := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hk]
      rfl
    rw [← hcpl, ← hc, product, score, score, tr, energy_right hk',
      energy_left (U := Kᵀ) (by rw [transpose_transpose, hk'])]
  · intro Z hz
    change (Kᵀ * P * K) *ᵥ flat (Uᵀ * Z * V) = 0
    rw [flat_change, mulVec_mulVec, Matrix.mul_assoc _ K, hk', Matrix.mul_one,
      ← mulVec_mulVec, hz, mulVec_zero]

end ATG.Shared
