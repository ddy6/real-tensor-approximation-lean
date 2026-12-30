import ATG.Scalar
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Sqrt

/-! Sum the scalar inequalities on a finite rectangular grid. -/
namespace ATG
open Finset
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A nonnegative array whose row and column sums are bounded by one. -/
structure Weights (w : ι × κ → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ w a
  row : ∀ i, ∑ j, w (i,j) ≤ 1
  col : ∀ j, ∑ i, w (i,j) ≤ 1

theorem marginal {w h : ι × κ → ℝ} (hw : Weights w) (hh : ∀ a, 0 ≤ h a) :
    ∑ a, ∑ b, w a * w b * h (a.1,b.2) ≤ ∑ a, h a := by
  have inner (a : ι × κ) : ∑ b, w a * w b * h (a.1,b.2) ≤ w a * ∑ j, h (a.1,j) := by
    rw [Fintype.sum_prod_type, sum_comm, mul_sum]
    apply sum_le_sum
    intro j _
    simp only [← sum_mul, ← mul_sum]
    calc
      _ ≤ w a * 1 * h (a.1,j) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw.col j) (hw.nonneg a))
          (hh _)
      _ = _ := by ring
  refine le_trans (sum_le_sum (fun a _ => inner a)) ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type (f := h)]
  apply sum_le_sum
  intro i _
  simp only [← sum_mul]
  exact mul_le_of_le_one_left (sum_nonneg fun j _ => hh (i,j)) (hw.row i)

theorem grid {w t : ι × κ → ℝ} (hw : Weights w) (ht : ∀ a, 0 ≤ t a)
    (hp : ∀ a b, t a * t b = t (a.1,b.2) * t (b.1,a.2)) {b : ℝ} (hb : 0 < b) :
    (∑ a, w a * reward b (t a))^2 ≤ 4*b * ∑ a, cost b (t a) := by
  let f (a c : ι × κ) := w a * w c * cost b (t (a.1,c.2))
  have hm : ∑ a, ∑ c, f a c ≤ ∑ a, cost b (t a) :=
    marginal (h := fun a => cost b (t a)) hw (fun a => by unfold cost; positivity)
  have hf : ∑ a, ∑ c, f c a = ∑ a, ∑ c, f a c := sum_comm
  rw [sq, sum_mul]
  simp only [mul_sum]
  calc
    _ ≤ ∑ a, ∑ c, 2*b*(f a c + f c a) := by
      apply sum_le_sum
      intro a _
      apply sum_le_sum
      intro c _
      have hr := rectangle hb (ht (a.1,c.2)) (ht (c.1,a.2)) (hp a c)
      dsimp [f]
      linarith only [mul_le_mul_of_nonneg_left hr (mul_nonneg (hw.nonneg a) (hw.nonneg c))]
    _ ≤ _ := by
      simp only [← mul_sum, sum_add_distrib]
      rw [hf]
      linarith only [mul_le_mul_of_nonneg_left hm hb.le]

end
end ATG
