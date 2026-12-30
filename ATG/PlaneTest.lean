import ATG.PlaneTestDefs
import ATG.SmallCoordinates
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A two-direction lower bound on the weighted inverse error. -/
namespace ATG.PTest
open Matrix Finset
noncomputable section

theorem map_dot {A : Mat} (hA : Aᵀ * A = 1) (x y : Vec) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hA, one_mulVec]

private def test (U : Mat) (x : Vec) : Mat := vecMulVec x (U *ᵥ x)
private def pairing (A B : Mat) := ∑ i, ∑ j, A i j * B i j
private def weighted (c e : Vec) (A B : Mat) :=
  ∑ i, ∑ j, (1+(c i*e j)^2)*A i j*B i j

private theorem weighted_test (c e x y : Vec) (U : Mat) (hU : Uᵀ * U = 1) :
    weighted c e (test U x) (test U y) =
      (x ⬝ᵥ y)^2 + ((diagonal c *ᵥ x) ⬝ᵥ (diagonal c *ᵥ y)) *
        ((diagonal e *ᵥ (U *ᵥ x)) ⬝ᵥ (diagonal e *ᵥ (U *ᵥ y))) := by
  rw [sq, ← map_dot hU x y]
  conv_rhs => lhs; lhs; rw [map_dot hU x y]
  unfold weighted
  simp only [test, vecMulVec, of_apply, dotProduct, mulVec_diagonal]
  rw [sum_mul, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

private theorem pair_test (c e x : Vec) (U W : Mat) (hx : x ⬝ᵥ x = 1)
    (hU : Uᵀ * U = 1) :
    pairing (test U x) (Uᵀ - diagonal c * W * diagonal e) = 1-val c e U W x := by
  have h₁ : pairing (test U x) Uᵀ = 1 := by
    have h := map_dot hU x x
    rw [hx] at h
    rw [← h, pairing, sum_comm]
    change _ = ∑ j, (U *ᵥ x) j * (U *ᵥ x) j
    apply sum_congr rfl
    intro j _
    conv_rhs => lhs; rw [show (U *ᵥ x) j = ∑ i, U j i*x i from rfl]
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    simp only [test, vecMulVec, of_apply, transpose_apply]
    ring
  have h₂ : pairing (test U x) (diagonal c * W * diagonal e) = val c e U W x := by
    unfold pairing val
    simp only [test, vecMulVec, of_apply, Matrix.mul_diagonal, diagonal_mul, dotProduct,
      mulVec_diagonal]
    apply sum_congr rfl
    intro i _
    rw [show (W *ᵥ (diagonal e *ᵥ (U *ᵥ x))) i =
      ∑ j, W i j * (diagonal e *ᵥ (U *ᵥ x)) j from rfl, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [mulVec_diagonal]
    ring
  rw [← h₁, ← h₂]
  simp only [pairing, sub_apply, mul_sub, sum_sub_distrib]

private theorem test_bound (c e : Vec) (R A B : Mat) (k l : ℝ) :
    2*k*pairing A R + 2*l*pairing B R - k^2*weighted c e A A -
      l^2*weighted c e B B - 2*k*l*weighted c e A B ≤
      ∑ i, ∑ j, (R i j)^2/(1+(c i*e j)^2) := by
  simp only [pairing, weighted, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (R i j - (1+(c i*e j)^2)*(k*A i j + l*B i j))]

/-- The two test matrices are orthogonal both in the original coordinates and
after weighting. Their squared weighted lengths are 1+p² and 1+q². -/
theorem delta_test (c e : Vec) (U W : Mat) (x y : Vec)
    (hU : Uᵀ * U = 1) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hxy : x ⬝ᵥ y = 0)
    (hcx : (diagonal c *ᵥ x) ⬝ᵥ (diagonal c *ᵥ y) = 0) (k l : ℝ) :
    2*k*(1-val c e U W x) + 2*l*(1-val c e U W y) -
      k^2*(1+p2 c e U x) - l^2*(1+p2 c e U y) ≤ SmallCoordinates.err c e U W := by
  have h := test_bound c e (Uᵀ-diagonal c * W * diagonal e) (test U x) (test U y) k l
  rw [pair_test c e x U W hx hU, pair_test c e y U W hy hU,
    weighted_test c e x x U hU, weighted_test c e y y U hU, weighted_test c e x y U hU,
    hx, hy, hxy, hcx, one_pow, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero, mul_zero,
    sub_zero] at h
  exact h

end
end ATG.PTest
