import ATG.StrictSupport

/-! Zero propagation through the crossed orthogonal overlap. -/
namespace ATG.Strict
open Finset Matrix SmallCoordinates
noncomputable section

private theorem row_exists (U : Mat) (hU : Uᵀ * U = 1) (i : I) : ∃ j, U i j ≠ 0 := by
  by_contra! he
  have hs := LogFree.row_sq (Matrix.mul_eq_one_comm.mp hU) i
  simp [he] at hs

private theorem col_exists (U : Mat) (hU : Uᵀ * U = 1) (i : I) : ∃ j, U j i ≠ 0 := by
  by_contra! he
  have hs := LogFree.col_sq hU i
  simp [he] at hs

variable (f : Frame Grid)

private theorem count_le_four (i j : I) (hi : ∀ l, f.t (i,l) = 0)
    (hj : ∀ k, f.t (k,j) = 0) : ∑ a, active f a ≤ 4 := by
  have hrow (k : I) : (∑ l, active f (k,l)) ≤ 2 := by
    have h0 : active f (k,j) = 0 := by simp [active, hj]
    rw [← sum_erase_add _ (fun l => active f (k,l)) (mem_univ j), h0, add_zero]
    refine le_trans (sum_le_sum (fun l _ => active_le f (k,l))) ?_
    rw [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem (mem_univ j), card_univ]
    norm_num [I]
  have hz : (∑ l, active f (i,l)) = 0 := by simp [active, hi]
  rw [Fintype.sum_prod_type, ← sum_erase_add _ (fun k => ∑ l, active f (k,l))
      (mem_univ i), hz, add_zero]
  refine le_trans (sum_le_sum (fun k _ => hrow k)) ?_
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i), card_univ]
  norm_num [I]

/-- A missing row forces a missing column, and conversely. -/
theorem support_small (U W : Mat) (hv : f.V = cross W U)
    (hU : Uᵀ * U = 1) (hW : Wᵀ * W = 1) (hl : energy f.Δ ≤ 0)
    (hz : (∃ i, ∀ j, f.t (i,j) = 0) ∨ (∃ j, ∀ i, f.t (i,j) = 0)) :
    ∑ a, active f a ≤ 4 := by
  rcases hz with ⟨i, hi⟩ | ⟨j, hj⟩
  · obtain ⟨l,hl'⟩ := row_exists W hW i
    refine count_le_four f i l hi ?_
    intro k
    obtain ⟨j,hj⟩ := col_exists U hU k
    apply unmixed f hl (hi j)
    rw [hv]
    exact mul_ne_zero hl' hj
  · obtain ⟨k,hk⟩ := row_exists U hU j
    refine count_le_four f k j ?_ hj
    intro l
    obtain ⟨i,hi⟩ := col_exists W hW l
    apply unmixed f hl (hj i)
    rw [hv]
    exact mul_ne_zero hi hk

theorem strict_frame (c e : I → ℝ) (U W : Mat)
    (ht : ∀ a, f.t a = c a.1 * e a.2) (hv : f.V = cross W U)
    (hU : Uᵀ * U = 1) (hW : Wᵀ * W = 1) (htr : f.P.trace = 2)
    (hz : (∃ i, c i = 0) ∨ (∃ j, e j = 0)) :
    2*trace f.P + 2*trace f.N - energy f.Δ < 6 := by
  have hn : 2*trace f.N ≤ 2 := by
    rcases hz with ⟨i,hi⟩ | ⟨j,hj⟩
    · exact zero_row f c e U W ht hv hU hW i hi
    · exact zero_col f c e U W ht hv hU hW j hj
  by_contra! hh
  have hl : energy f.Δ ≤ 0 := by linarith only [hh, hn, htr]
  have hc := support_small f U W hv hU hW hl (by
    rcases hz with ⟨i,hi⟩ | ⟨j,hj⟩
    · exact Or.inl ⟨i,fun j => by rw [ht]; simp [hi]⟩
    · exact Or.inr ⟨j,fun i => by rw [ht]; simp [hj]⟩)
  linarith only [hc, active_count f hl, hh, energy_nonneg f.Δ]

end
end ATG.Strict
