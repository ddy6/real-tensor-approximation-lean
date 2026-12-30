import ATG.SVDFrame
import Mathlib.LinearAlgebra.Matrix.Spectrum

/-! A square real singular value decomposition, valid without rank conditions. -/

namespace ATG
open Matrix

/-- Orthogonal diagonalization of the column Gram matrix supplies the right
singular frame. Normalizing and extending its images supplies the left frame.
The values are nonnegative, with zero values retained and no ordering required. -/
theorem exists_real_svd {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℝ) :
    ∃ (U V : Matrix ι ι ℝ) (c : ι → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧
      (∀ i, 0 ≤ c i) ∧ C * V = U * Matrix.diagonal c := by
  have h : (Cᵀ * C).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_transpose_mul_self C
  let V : Matrix ι ι ℝ := h.eigenvectorUnitary
  have hv : Vᵀ * V = 1 := by
    have hh : star V * V = 1 := unitary.coe_star_mul_self h.eigenvectorUnitary
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hh
  have hd : (C * V)ᵀ * (C * V) = diagonal (RCLike.ofReal ∘ h.eigenvalues) := by
    rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Vᵀ Cᵀ C]
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      h.star_mul_self_mul_eq_diagonal
  obtain ⟨U, c, hu, hu', hc, he⟩ := orthogonal_frame (C * V) _ hd
  exact ⟨U, V, c, hu, hu', hv, Matrix.mul_eq_one_comm.mp hv, hc, he⟩

end ATG
