import ATG.SmallCoordinates
import Mathlib.Data.Real.StarOrdered
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Partial trace over the second tensor leg. For a fixed left map and
first crossed factor, this reduces the trace and energy to a linear
form and a positive semidefinite quadratic form in the second factor. -/

namespace ATG.Compression
open Matrix Finset
open scoped Kronecker
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Unnormalized partial trace over the second tensor leg. -/
def ptr (T : Matrix (ι × ι) (ι × ι) ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ∑ k, T (i,k) (j,k)

theorem trace_ptr (T : Matrix (ι × ι) (ι × ι) ℝ) :
    trace (ptr T) = trace T := by
  simp only [trace, diag_apply, ptr, of_apply, Fintype.sum_prod_type]

theorem ptr_transpose (T : Matrix (ι × ι) (ι × ι) ℝ) :
    ptr Tᵀ = (ptr T)ᵀ := rfl

/-- Partial trace is a sum of principal submatrices. -/
theorem ptr_posSemidef {T : Matrix (ι × ι) (ι × ι) ℝ} (h : T.PosSemidef) :
    (ptr T).PosSemidef := by
  classical
  let S (k : ι) := T.submatrix (fun i => (i,k)) (fun i => (i,k))
  have he : ptr T = ∑ k, S k := by
    ext i j
    simp only [ptr, of_apply, Matrix.sum_apply, S, submatrix_apply]
  have hp (s : Finset ι) : (∑ k ∈ s, S k).PosSemidef := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty]; exact PosSemidef.zero
    | @insert k s hk ih =>
      rw [sum_insert hk]
      exact (h.submatrix (fun i => (i,k))).add ih
  rw [he]
  exact hp univ

theorem ptr_gram_posSemidef (T : Matrix (ι × ι) (ι × ι) ℝ) :
    (ptr (Tᵀ*T)).PosSemidef := by
  apply ptr_posSemidef
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self T

theorem ptr_gram_symm (T : Matrix (ι × ι) (ι × ι) ℝ) :
    (ptr (Tᵀ*T))ᵀ = ptr (Tᵀ*T) := by
  rw [← ptr_transpose, transpose_mul, transpose_transpose]

theorem ptr_gram_nonneg (T : Matrix (ι × ι) (ι × ι) ℝ) (E : Matrix ι ι ℝ) :
    0 ≤ trace (Eᵀ * ptr (Tᵀ*T) * E) := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    ((ptr_gram_posSemidef T).conjTranspose_mul_mul_same E).trace_nonneg

variable [DecidableEq ι]

theorem ptr_mul_kronecker (T : Matrix (ι × ι) (ι × ι) ℝ) (E : Matrix ι ι ℝ) :
    ptr (T * (E ⊗ₖ (1 : Matrix ι ι ℝ))) = ptr T * E := by
  ext i j
  simp only [ptr, of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
    if_true, Finset.sum_mul]
  exact sum_comm

omit [Fintype ι] in
private theorem transpose_tensor_one (E : Matrix ι ι ℝ) :
    (E ⊗ₖ (1 : Matrix ι ι ℝ))ᵀ = Eᵀ ⊗ₖ (1 : Matrix ι ι ℝ) := by
  change Eᵀ ⊗ₖ (1 : Matrix ι ι ℝ)ᵀ = _
  rw [transpose_one]

theorem ptr_kronecker_mul (T : Matrix (ι × ι) (ι × ι) ℝ) (E : Matrix ι ι ℝ) :
    ptr ((E ⊗ₖ (1 : Matrix ι ι ℝ)) * T) = E * ptr T := by
  apply Matrix.transpose_injective
  rw [← ptr_transpose, transpose_mul, transpose_tensor_one, ptr_mul_kronecker,
    ptr_transpose, transpose_mul]

theorem cross_factor (Q : Matrix (ι × ι) (ι × ι) ℝ) (C E : Matrix ι ι ℝ) :
    Q * cross C E = (Q * cross C 1) * (E ⊗ₖ (1 : Matrix ι ι ℝ)) := by
  rw [Matrix.mul_assoc, cross_mul_kronecker, Matrix.mul_one, Matrix.one_mul]

/-- The linear term for arbitrary left map Q. -/
theorem trace_cross (Q : Matrix (ι × ι) (ι × ι) ℝ) (C E : Matrix ι ι ℝ) :
    trace (Q * cross C E) = trace (ptr (Q * cross C 1) * E) := by
  rw [cross_factor, ← trace_ptr, ptr_mul_kronecker]

theorem energy_mul_kronecker (T : Matrix (ι × ι) (ι × ι) ℝ) (E : Matrix ι ι ℝ) :
    energy (T * (E ⊗ₖ (1 : Matrix ι ι ℝ))) = trace (Eᵀ * ptr (Tᵀ*T) * E) := by
  rw [energy, transpose_mul, transpose_tensor_one, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ Tᵀ T, ← trace_ptr, ptr_mul_kronecker, ptr_kronecker_mul]

/-- The quadratic term uses a Gram matrix independent of the second factor. -/
theorem energy_cross (Q : Matrix (ι × ι) (ι × ι) ℝ) (C E : Matrix ι ι ℝ) :
    let T := Q * cross C 1
    energy (Q * cross C E) = trace (Eᵀ * ptr (Tᵀ*T) * E) := by
  dsimp only
  rw [cross_factor Q C E, energy_mul_kronecker]

end
end ATG.Compression
