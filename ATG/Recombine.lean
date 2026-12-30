import ATG.Grid
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Field

/-! The index exchange and the first estimate of the sharp coefficient proof. -/

namespace ATG
open Finset
noncomputable section

private theorem productDenom (u v : ℝ) :
    (1+u*v)^2 ≤ (1+u^2)*(1+v^2) := by
  linarith only [sq_nonneg (u-v)]

/-- The sharp comparison uses the dimensions of the other two corners via
one minus the square of one minus their total normalized cost. -/
theorem recombine_scalar {x y u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : x*y = u*v) :
    let s := u^2 / (1+u^2) + v^2 / (1+v^2)
    4 * (x / (1+x^2)) * (y / (1+y^2)) ≤ s*(2-s) := by
  let s := u^2 / (1+u^2) + v^2 / (1+v^2)
  let D := (1+u^2)*(1+v^2)
  have hD : 0 < D := by unfold D; positivity
  have hF : 0 < 1+u*v := by positivity
  have h₁ : 4 * (x / (1+x^2)) * (y / (1+y^2)) ≤ 4*(u*v)/(1+u*v)^2 := by
    rw [← mul_div_assoc 4 x, div_mul_div_comm, mul_assoc 4, hp]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [← hp]
    exact productDenom x y
  have heq : (1-s)*D = (1-u*v)*(1+u*v) := by
    unfold s D
    field_simp
    ring
  have h₂ : (1-s)^2 * (1+u*v)^2 ≤ (1-u*v)^2 := by
    apply le_of_mul_le_mul_right _ (pow_pos hF 2)
    calc
      _ = (1-s)^2 * ((1+u*v)^2)^2 := by ring
      _ ≤ (1-s)^2 * D^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sq_nonneg _) (productDenom u v) 2) (sq_nonneg _)
      _ = _ := by rw [← mul_pow, heq, mul_pow]
  apply le_trans h₁
  rw [div_le_iff₀ (by positivity)]
  change _ ≤ s * (2-s) * _
  linarith only [h₂]

variable {ι : Type*} [Fintype ι]

/-- The second coordinates can be swapped across two full grids without
changing the finite sum. The underlying permutation is an involution. -/
theorem exchange_sum (f : (ι × ι) → (ι × ι) → ℝ) :
    ∑ a : ι × ι, ∑ b : ι × ι, f (a.1,b.2) (b.1,a.2) = ∑ a, ∑ b, f a b := by
  let σ : ((ι × ι) × (ι × ι)) ≃ ((ι × ι) × (ι × ι)) :=
    ⟨fun p => ((p.1.1,p.2.2),(p.2.1,p.1.2)),
      fun p => ((p.1.1,p.2.2),(p.2.1,p.1.2)), fun _ => rfl, fun _ => rfl⟩
  have hs := Equiv.sum_comp σ (fun p => f p.1 p.2)
  simp only [Fintype.sum_prod_type] at hs ⊢
  exact hs

/-- The only structural inputs on V and t are the rectangle identities.
The coefficients of V may carry either sign. -/
theorem recombine (V : Matrix (ι × ι) (ι × ι) ℝ) (t : ι × ι → ℝ)
    (ht : ∀ a, 0 ≤ t a)
    (hp : ∀ a b, t a * t b = t (a.1,b.2) * t (b.1,a.2))
    (hv : ∀ a b, V a a * V b b = V (a.1,b.2) (b.1,a.2) * V (b.1,a.2) (a.1,b.2)) :
    let h := fun a => (t a)^2 / (1 + (t a)^2)
    (2 * ∑ a, (t a / (1 + (t a)^2)) * |V a a|)^2 ≤
      ∑ a, ∑ b, (V a b)^2 * (h a + h b) * (2 - (h a + h b)) := by
  let h := fun a => (t a)^2 / (1 + (t a)^2)
  let K := fun a => t a / (1 + (t a)^2)
  let f := fun a b => (V a b)^2 * (h a + h b) * (2 - (h a + h b))
  let g := fun a b => (f a b + f b a)/2
  have he : ∑ a, ∑ b, g a b = ∑ a, ∑ b, f a b := by
    have hs : ∑ a, ∑ b, f b a = ∑ a, ∑ b, f a b := sum_comm
    simp only [g, ← sum_div, sum_add_distrib]
    rw [hs]; ring
  have hab (p q : ι × ι) :
      2 * (K p * |V p p|) * (2 * (K q * |V q q|)) ≤
        g (p.1,q.2) (q.1,p.2) := by
    let a := (p.1,q.2)
    let b := (q.1,p.2)
    let m := (h a + h b) * (2 - (h a + h b))
    have hk : 4 * K p * K q ≤ m :=
      recombine_scalar (ht a) (ht b) (hp p q)
    have hm : 0 ≤ m := le_trans
      (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (ht p) (by positivity)))
        (div_nonneg (ht q) (by positivity))) hk
    have habs : |V a b| * |V b a| ≤ ((V a b)^2 + (V b a)^2)/2 := by
      nlinarith only [sq_nonneg (|V a b| - |V b a|), sq_abs (V a b), sq_abs (V b a)]
    calc
      _ = 4*K p*K q * (|V p p| * |V q q|) := by ring
      _ = 4*K p*K q * (|V a b| * |V b a|) := by rw [← abs_mul, hv, abs_mul]
      _ ≤ m * (|V a b| * |V b a|) := mul_le_mul_of_nonneg_right hk (by positivity)
      _ ≤ m * (((V a b)^2 + (V b a)^2)/2) := mul_le_mul_of_nonneg_left habs hm
      _ = g a b := by dsimp [g, f, m]; ring
  change (2 * ∑ a, K a * |V a a|)^2 ≤ ∑ a, ∑ b, f a b
  rw [mul_sum, sq, sum_mul, ← he, ← exchange_sum g]
  apply sum_le_sum
  intro a _
  rw [mul_sum]
  exact sum_le_sum fun b _ => hab a b

open Matrix in
/-- Expand the weighted cost as a trace using the squared row and column
norms of an orthogonal matrix. No bounds on the entries of h are needed. -/
theorem expand_recombination [DecidableEq ι] (V : Matrix ι ι ℝ) (h : ι → ℝ)
    (hcol : Vᵀ * V = 1) (hrow : V * Vᵀ = 1) :
    ∑ a, ∑ b, (V a b)^2 * (h a + h b) * (2 - (h a + h b)) =
      2 * ((diagonal h).trace + (diagonal h * (1 - diagonal h - V * diagonal h * Vᵀ)).trace) := by
  have hr (a) : ∑ b, (V a b)^2 = 1 := by
    simpa only [Matrix.mul_apply, transpose_apply, one_apply_eq, sq] using
      congrArg (fun M : Matrix ι ι ℝ => M a a) hrow
  have hc (b) : ∑ a, (V a b)^2 = 1 := by
    simpa only [Matrix.mul_apply, transpose_apply, one_apply_eq, sq] using
      congrArg (fun M : Matrix ι ι ℝ => M b b) hcol
  let f := fun a => 2*h a - (h a)^2
  have h₁ : ∑ a, ∑ b, (V a b)^2 * f a = ∑ a, f a := by
    simp only [← sum_mul, hr, one_mul]
  have h₂ : ∑ a, ∑ b, (V a b)^2 * f b = ∑ a, f a := by
    rw [sum_comm]
    simp only [← sum_mul, hc, one_mul]
  have hh (a) : (V * diagonal h * Vᵀ) a a = ∑ b, (V a b)^2 * h b := by
    rw [Matrix.mul_apply]
    apply sum_congr rfl
    intro b _
    rw [Matrix.mul_diagonal, transpose_apply]; ring
  calc
    _ = ∑ a, ∑ b, ((V a b)^2 * f a + (V a b)^2 * f b -
        2 * h a * ((V a b)^2 * h b)) := by
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      dsimp [f]; ring
    _ = _ := by
      simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, h₁, h₂,
        trace, diag_apply, diagonal_mul, sub_apply, diagonal_apply_eq,
        one_apply_eq, hh]
      rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro a _
      dsimp [f]; ring


open Matrix in
/-- The same bound controls any weight of absolute value at most one,
including the coefficient 1 - (1 - 2h)² of the trace correction. -/
theorem trace_recombination [DecidableEq ι] (V : Matrix ι ι ℝ)
    (k d : ι → ℝ) (hk : ∀ a, 0 ≤ k a) (hd : ∀ a, |d a| ≤ 1) :
    |(diagonal d * (V * diagonal k)).trace| ≤ ∑ a, k a * |V a a| := by
  unfold Matrix.trace
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
  intro a _
  rw [diag_apply, diagonal_mul, Matrix.mul_diagonal, abs_mul, abs_mul,
    abs_of_nonneg (hk a), mul_comm (k a)]
  exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (hk _)) (hd a)

open Matrix in
/-- Combining the trace expansion and the exchange yields the inequality
directly in the normalization used for the projection argument. -/
theorem recombine_trace [DecidableEq ι] (V : Matrix (ι × ι) (ι × ι) ℝ)
    (t : ι × ι → ℝ) (ht : ∀ a, 0 ≤ t a)
    (hp : ∀ a b, t a * t b = t (a.1,b.2) * t (b.1,a.2))
    (hv : ∀ a b, V a a * V b b = V (a.1,b.2) (b.1,a.2) * V (b.1,a.2) (a.1,b.2))
    (hcol : Vᵀ * V = 1) (hrow : V * Vᵀ = 1) :
    let H := diagonal (fun a => (t a)^2 / (1 + (t a)^2))
    (2 * ∑ a, (t a / (1 + (t a)^2)) * |V a a|)^2 ≤
      2 * (H.trace + (H * (1 - H - V * H * Vᵀ)).trace) :=
  (recombine V t ht hp hv).trans_eq
    (expand_recombination V (fun a => (t a)^2 / (1 + (t a)^2)) hcol hrow)

end
end ATG
