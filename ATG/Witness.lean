import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A polynomial family for the real three-dimensional problem. -/
namespace ATG.Three
noncomputable section

abbrev I := Fin 3
abbrev Mat := I → I → ℝ
abbrev Tensor := I → I → I → I → ℝ

def channels (A B D F C E : Mat) : Tensor := fun i j k l =>
  A i j * B k l + D i j * F k l + C i l * E j k

def trace (X : Tensor) : ℝ := ∑ i, ∑ j, X i j i j
def normSq (X : Tensor) : ℝ := ∑ i, ∑ j, ∑ k, ∑ l, (X i j k l)^2

def left (j : I) (t : ℝ) : Mat := fun a b =>
  if a = 0 ∧ b = j then 2 else if a = j ∧ b = 0 then -2*t else 0

def right (j : I) (t : ℝ) : Mat := fun a b =>
  if a = 0 ∧ b = j then t else if a = j ∧ b = 0 then -1 else 0

def first (t : ℝ) : Mat := fun a b => if a = b then (if a = 0 then 2 else t) else 0
def second (t : ℝ) : Mat := fun a b => if a = b then (if a = 0 then t else 1) else 0

def family (t : ℝ) := channels (left 1 t) (right 1 t) (left 2 t) (right 2 t)
  (first t) (second t)

theorem family_trace (t : ℝ) : trace (family t) = 12*t := by
  simp +decide [trace, Fin.sum_univ_succ, family, channels, left, right, first, second]
  ring

set_option maxHeartbeats 2000000 in
theorem family_norm (t : ℝ) : normSq (family t) = 24*t^2 + 2*t^4 := by
  simp +decide [normSq, Fin.sum_univ_succ, family, channels, left, right, first, second]
  ring

/-- Every real number strictly below six is beaten by a genuine finite tensor
with two ordinary channels and one crossed channel. -/
theorem above_every_lower {b : ℝ} (hb : b < 6) :
    ∃ A B D F C E : Mat, 0 < normSq (channels A B D F C E) ∧
      b < (trace (channels A B D F C E))^2 / normSq (channels A B D F C E) := by
  let t : ℝ := min 1 (6-b)
  have ht : 0 < t := lt_min (by norm_num) (by linarith)
  have h1 : t ≤ 1 := min_le_left _ _
  have h2 : t ≤ 6-b := min_le_right _ _
  have h3 : 0 < 24*t^2 + 2*t^4 := by positivity
  refine ⟨left 1 t, right 1 t, left 2 t, right 2 t, first t, second t, ?_⟩
  change 0 < normSq (family t) ∧ b < (trace (family t))^2 / normSq (family t)
  rw [family_trace, family_norm, lt_div_iff₀ h3]
  refine ⟨h3, ?_⟩
  have h4 : b * t^2 < 12*(6-b) := by
    nlinarith only [mul_lt_mul_of_pos_right hb (sq_pos_of_pos ht),
      mul_le_mul_of_nonneg_left h1 ht.le, h2, ht]
  linarith only [mul_lt_mul_of_pos_left h4 (sq_pos_of_pos ht)]

end
end ATG.Three
