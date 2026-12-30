import ATG.Energy
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Weighted column contraction for a missed skew direction.

Working on the dual side avoids a matrix inverse. In particular, the
diagonal entries c and e may vanish. -/
namespace ATG
open Matrix Finset
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Frobenius control of the action of a matrix on a single vector. -/
theorem energy_mulVec (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    ∑ i, (A *ᵥ x) i ^ 2 ≤ energy A * ∑ i, x i ^ 2 := by
  rw [energy_entries, sum_mul]
  apply sum_le_sum
  intro i _
  exact sum_mul_sq_le_sq_mul_sq univ (fun j => A i j) x

variable [DecidableEq ι]

/-- The transpose contracts for both the ordinary and c-weighted norms,
hence for every positive combination used in the column test. -/
theorem weighted_skew_dual (c : ι → ℝ) (H : Matrix ι ι ℝ) (hs : Hᵀ = -H)
    (hn : energy (diagonal c * H) = 1) (x : ι → ℝ) (a : ℝ) :
    ∑ i, (1+(c i*a)^2) * (((diagonal c * H)ᵀ *ᵥ x) i)^2 ≤
      ∑ i, (1+(c i*a)^2) * (x i)^2 := by
  let A := diagonal c * H
  have h₁ := energy_mulVec Aᵀ x
  rw [energy_transpose, show energy A = 1 from hn, one_mul] at h₁
  have h₂ := energy_mulVec A (diagonal c *ᵥ x)
  rw [show energy A = 1 from hn, one_mul] at h₂
  have hskew : diagonal c * Aᵀ = -(A * diagonal c) := by
    unfold A
    rw [transpose_mul, diagonal_transpose, hs, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc]
  have h₃ : ∑ i, (c i * (Aᵀ *ᵥ x) i)^2 ≤ ∑ i, (c i * x i)^2 := by
    simp only [← mulVec_diagonal, mulVec_mulVec, hskew, Matrix.neg_mulVec, Pi.neg_apply,
      neg_sq]
    simpa only [mulVec_mulVec] using h₂
  have hsplit (v : ι → ℝ) : ∑ i, (1+(c i*a)^2)*(v i)^2 =
      (∑ i, (v i)^2) + a^2 * ∑ i, (c i * v i)^2 := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [hsplit, hsplit]
  exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₃ (sq_nonneg a))

private theorem dual_square_eq (x d : ℝ) (hd : 0 < d) :
    x^2/d = 2 * (x/d*x) - d*(x/d)^2 := by field_simp; ring

private theorem dual_square_le (x y d : ℝ) (hd : 0 < d) :
    2 * (y*x) - d*y^2 ≤ x^2/d := by
  rw [le_div_iff₀ hd]
  linarith only [sq_nonneg (x-d*y)]

omit [DecidableEq ι] in
/-- Transfer a diagonal-weighted bound on the transpose to a bound
on the original map with reciprocal weights. -/
theorem reciprocal_contraction (A : Matrix ι ι ℝ) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (hh : ∀ x : ι → ℝ, ∑ i, d i * ((Aᵀ *ᵥ x) i)^2 ≤ ∑ i, d i * (x i)^2) (v : ι → ℝ) :
    ∑ i, ((A *ᵥ v) i)^2 / d i ≤ ∑ i, (v i)^2 / d i := by
  let x := fun i => (A *ᵥ v) i / d i
  have he : ∑ i, x i * (A *ᵥ v) i = ∑ i, (Aᵀ *ᵥ x) i * v i := by
    rw [mulVec_transpose]
    exact dotProduct_mulVec x A v
  calc
    _ = ∑ i, (2*(x i * (A *ᵥ v) i) - d i * (x i)^2) := by
      exact sum_congr rfl fun i _ => dual_square_eq _ _ (hd i)
    _ ≤ ∑ i, (2*((Aᵀ *ᵥ x) i * v i) - d i * ((Aᵀ *ᵥ x) i)^2) := by
      rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, he]
      exact sub_le_sub_left (hh x) _
    _ ≤ _ := sum_le_sum fun i _ => dual_square_le _ _ _ (hd i)

/-- The weighted skew inequality in the original matrix coordinates.
The orientation is fixed by the factor c on the left of H. -/
theorem weighted_skew (c e : ι → ℝ) (H M : Matrix ι ι ℝ)
    (hs : Hᵀ = -H) (hn : energy (diagonal c * H) = 1) :
    (∑ i, ∑ j, ((diagonal c * H * M) i j)^2 / (1+(c i*e j)^2)) ≤
      ∑ i, ∑ j, (M i j)^2 / (1+(c i*e j)^2) := by
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro j _
  exact reciprocal_contraction (diagonal c * H) (fun i => 1+(c i*e j)^2)
    (fun i => by positivity) (fun x => weighted_skew_dual c H hs hn x (e j))
    (fun i => M i j)

end
end ATG
