import ATG.SmallCoordinates
import ATG.SkewTest
import ATG.Supremum

/-! Dimension three, including singular factors. A vanishing row or column of
the product grid contributes nothing to the normalized trace. -/

namespace ATG
open Matrix Finset
noncomputable section

namespace SmallCoordinates

private theorem entry_bound (a b t : ℝ) :
    2 * (a * b * (t / (1+t^2))) ≤ (a^2+b^2)/2 := by
  have h : 0 < 1+t^2 := by positivity
  field_simp
  linarith only [sq_nonneg (a*t-b), sq_nonneg (b*t-a)]

theorem weight_swap (c e : I → ℝ) (U W : Mat) :
    weight c e U W = weight e c W U := by
  unfold weight
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [mul_comm (W j i), mul_comm (c j)]

theorem weight_missing (c e : I → ℝ) (U W : Mat)
    (hU : Uᵀ * U = 1) (hW : Wᵀ * W = 1) (i : I) (hi : c i = 0) :
    2 * weight c e U W ≤ 2 := by
  let g (k : I) := ∑ j, W k j * U j k * (c k * e j / (1+(c k*e j)^2))
  have hrow (k : I) : 2*g k ≤ 1 := by
    unfold g
    rw [mul_sum]
    refine le_trans (sum_le_sum (fun j _ => entry_bound (W k j) (U j k) (c k * e j))) ?_
    rw [← sum_div, sum_add_distrib, LogFree.row_sq (Matrix.mul_eq_one_comm.mp hW),
      LogFree.col_sq hU]
    norm_num
  have hzero : g i = 0 := by simp [g,hi]
  change 2 * (∑ k, g k) ≤ 2
  rw [← sum_erase_add _ g (mem_univ i), hzero, add_zero, mul_sum]
  refine le_trans (sum_le_sum (fun k _ => hrow k)) ?_
  rw [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem (mem_univ i), card_univ]
  norm_num [I]

end SmallCoordinates

/-- A singular first factor forces twice the normalized trace to be at most two. -/
theorem zero_row (f : Frame (Fin 3 × Fin 3)) (c e : Fin 3 → ℝ)
    (U W : Matrix (Fin 3) (Fin 3) ℝ)
    (ht : ∀ a, f.t a = c a.1 * e a.2) (hv : f.V = cross W U)
    (hU : Uᵀ * U = 1) (hW : Wᵀ * W = 1) (i : Fin 3) (hi : c i = 0) :
    2*trace f.N ≤ 2 := by
  rw [SmallCoordinates.weight_trace f c e U W ht hv]
  exact SmallCoordinates.weight_missing c e U W hU hW i hi

/-- The transposed test covers a singular second factor. -/
theorem zero_col (f : Frame (Fin 3 × Fin 3)) (c e : Fin 3 → ℝ)
    (U W : Matrix (Fin 3) (Fin 3) ℝ)
    (ht : ∀ a, f.t a = c a.1 * e a.2) (hv : f.V = cross W U)
    (hU : Uᵀ * U = 1) (hW : Wᵀ * W = 1) (j : Fin 3) (hj : e j = 0) :
    2*trace f.N ≤ 2 := by
  rw [SmallCoordinates.weight_trace f c e U W ht hv, SmallCoordinates.weight_swap]
  exact SmallCoordinates.weight_missing e c W U hW hU j hj

/-- The full matrix bound from the single missed skew direction. -/
theorem F_small_simple : F (Fin 3) 2 ≤ 642519225/100000000 := by
  apply F_le
  intro C E M hr
  obtain ⟨f,c,e,U,W,ht,hv,hU,hW,hc,_,htr,hmismatch,hs⟩ := small_coordinates C E M hr
  refine le_trans hs ?_
  by_cases hpos : ∀ i, 0 < c i
  · exact f.skew_score c e U W ht hv hU hpos htr hmismatch
  · push Not at hpos
    obtain ⟨i, hi⟩ := hpos
    have hz := zero_row f c e U W ht hv hU hW i (le_antisymm hi (hc i))
    linarith only [hz, energy_nonneg f.Δ]

end
end ATG
