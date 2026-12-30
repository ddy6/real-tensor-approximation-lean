import ATG.Scalar
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing

/-! Frobenius energy and orthogonal changes of coordinates. -/
namespace ATG
open Matrix Finset
noncomputable section

variable {ι : Type*} [Fintype ι]

def energy (X : Matrix ι ι ℝ) : ℝ := trace (Xᵀ * X)

theorem energy_entries (X : Matrix ι ι ℝ) :
    energy X = ∑ i, ∑ j, X i j ^ 2 := by
  simp only [energy, trace, diag_apply, mul_apply, transpose_apply, sq]
  exact sum_comm

theorem energy_nonneg (X : Matrix ι ι ℝ) : 0 ≤ energy X := by
  rw [energy_entries]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem energy_add (X Y : Matrix ι ι ℝ) :
    energy (X+Y) = energy X + 2 * trace (Xᵀ * Y) + energy Y := by
  have h : trace (Yᵀ * X) = trace (Xᵀ * Y) := by
    rw [← trace_transpose (Yᵀ * X), transpose_mul, transpose_transpose]
  simp only [energy, transpose_add, Matrix.add_mul, Matrix.mul_add, trace_add, h]
  ring

theorem energy_sub (X Y : Matrix ι ι ℝ) :
    energy (X-Y) = energy X - 2 * trace (Xᵀ * Y) + energy Y := by
  have h : trace (Yᵀ * X) = trace (Xᵀ * Y) := by
    rw [← trace_transpose (Yᵀ * X), transpose_mul, transpose_transpose]
  simp only [energy, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub, h]
  ring

theorem energy_add_le (X Y : Matrix ι ι ℝ) :
    energy (X+Y) ≤ 2*energy X + 2*energy Y := by
  have h := energy_nonneg (X-Y)
  rw [energy_sub] at h
  rw [energy_add]
  linarith

theorem energy_neg (X : Matrix ι ι ℝ) : energy (-X) = energy X := by
  simp [energy]

theorem energy_transpose (X : Matrix ι ι ℝ) : energy Xᵀ = energy X := by
  rw [energy, energy, transpose_transpose, trace_mul_comm]

theorem energy_left [DecidableEq ι] {U : Matrix ι ι ℝ} (h : Uᵀ * U = 1) (X : Matrix ι ι ℝ) :
    energy (U * X) = energy X := by
  rw [energy, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, h, Matrix.one_mul]
  rfl

theorem energy_right [DecidableEq ι] {U : Matrix ι ι ℝ} (h : U * Uᵀ = 1) (X : Matrix ι ι ℝ) :
    energy (X * U) = energy X := by
  rw [← energy_transpose, transpose_mul, energy_left (by rw [transpose_transpose, h]),
    energy_transpose]

theorem energy_projection {P : Matrix ι ι ℝ} (hs : Pᵀ = P) (hp : P*P=P)
    (X : Matrix ι ι ℝ) : energy (P*X) = trace (Xᵀ * P * X) := by
  rw [energy, transpose_mul, hs, ← Matrix.mul_assoc, Matrix.mul_assoc Xᵀ P P, hp]

theorem energy_split [DecidableEq ι] {P : Matrix ι ι ℝ} (hs : Pᵀ = P) (hp : P*P=P)
    (X : Matrix ι ι ℝ) : energy ((1-P)*X) + energy (P*X) = energy X := by
  rw [energy_projection hs hp, energy_projection (by rw [transpose_sub, transpose_one, hs])
    (by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hp, sub_self,
      sub_zero]), Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, trace_sub, sub_add_cancel]
  rfl

theorem energy_shift [DecidableEq ι] (X : Matrix ι ι ℝ) :
    (Fintype.card ι : ℝ) - energy (1-X) = 2*X.trace - energy X := by
  rw [energy_sub, transpose_one, Matrix.one_mul, show energy (1 : Matrix ι ι ℝ) =
      (Fintype.card ι : ℝ) by rw [energy, transpose_one, Matrix.one_mul, trace_one]]
  ring

theorem energy_diagonal [DecidableEq ι] {d : ι → ℝ} (hd : ∀ i, (d i)^2 ≤ 1) (X : Matrix ι ι ℝ) :
    energy (X * diagonal d) ≤ energy X := by
  rw [energy_entries, energy_entries]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [mul_diagonal, mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (hd j)

theorem energy_bound_trace {X Y : Matrix ι ι ℝ} {c L : ℝ}
    (hc : 0 < c) (hx : energy X ≤ c^2 * L) (hy : energy Y ≤ L) :
    -trace (X * Y) ≤ c * L := by
  have h := energy_nonneg (Xᵀ + c • Y)
  rw [energy_add, energy_transpose, transpose_transpose, Matrix.mul_smul, trace_smul,
    smul_eq_mul] at h
  have he : energy (c • Y) = c^2 * energy Y := by
    simp only [energy_entries, smul_apply, smul_eq_mul, mul_pow, mul_sum]
  rw [he] at h
  apply le_of_mul_le_mul_left _ hc
  linarith only [h,hx,mul_le_mul_of_nonneg_left hy (sq_nonneg c)]

end
end ATG
