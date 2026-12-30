import ATG.Escape
import ATG.Strict
import ATG.Interpretation

/-! If the lower bound fails to be exact, the optimum has full crossed ranks,
exact ordinary rank two, and a scale fixed by the first-order identity. -/
namespace ATG
open Matrix SmallCoordinates
noncomputable section

theorem ranks_at_six (C E : Mat) (M : Big) (hr : M.rank ≤ 2)
    (hs : 6 ≤ score (M + cross C E)) :
    M.rank = 2 ∧ C.rank = 3 ∧ E.rank = 3 := by
  have hm : ¬ M.rank ≤ 1 := by
    intro h
    have hu := hs.trans ((score_le_F C E M h).trans
      (F_log_free (by decide) (by decide)))
    norm_num at hu
  have hsing : ¬ (C.rank < 3 ∨ E.rank < 3) := fun h =>
    (not_lt.mpr hs) (singular_strict C E M hr h)
  have hc : C.rank ≤ 3 := by simpa [I] using C.rank_le_card_width
  have he : E.rank ≤ 3 := by simpa [I] using E.rank_le_card_width
  omega

/-- The same finite tensor simultaneously attains the score and the trace
ratio. Its trace and squared Frobenius norm both equal the optimum. -/
theorem full_rank_optimum (h : 6 < F (Fin 3) 2) :
    ∃ (C E : Mat) (M : Big), M.rank = 2 ∧ C.rank = 3 ∧ E.rank = 3 ∧
      let X := M + cross C E
      score X = F (Fin 3) 2 ∧ trace X = F (Fin 3) 2 ∧ energy X = F (Fin 3) 2 ∧
      trace X ^ 2 / energy X = F (Fin 3) 2 := by
  obtain ⟨C,E,M,hr,hs⟩ := attainment_above_six h
  have hi := h.trans_eq hs.symm
  obtain ⟨hm,hc,he⟩ := ranks_at_six C E M hr hi.le
  let X := M + cross C E
  have hx : X ≠ 0 := by
    intro heq
    change 6 < score X at hi
    norm_num [heq,score,energy] at hi
  have hp := energy_positive hx
  have hu := (div_le_iff₀ hp).mp (ratio_le_F C E M hr hp)
  change trace X ^ 2 ≤ F (Fin 3) 2 * energy X at hu
  change score X = F (Fin 3) 2 at hs
  refine ⟨C,E,M,hm,hc,he,hs,?_⟩
  unfold score at hs
  have ht : trace X = energy X := by
    have hz : (trace X - energy X)^2 ≤ 0 := by
      linarith only [hu,congrArg (fun a : ℝ => a * energy X) hs]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _)))
  change trace X = _ ∧ energy X = _ ∧ trace X ^ 2 / energy X = _
  refine ⟨by linarith,by linarith,?_⟩
  rw [ht,sq,mul_div_cancel_right₀ _ hp.ne']
  linarith

end
end ATG
