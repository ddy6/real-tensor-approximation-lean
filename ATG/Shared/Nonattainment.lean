import ATG.Shared.StrictScore
import ATG.Shared.AxisBound
import ATG.Shared.LevelBound
import ATG.Shared.DeficitBound
import ATG.Shared.HeadBest
import ATG.Shared.TailBest
import ATG.Shared.TightCut
import ATG.Shared.Finite

/-! No finite tensor attains the unrestricted value. -/
namespace ATG
open Matrix
open Shared

theorem Shared.strict_cut : StrictCut :=
  tight_cut level_bound axis_bound deficit_bound head_best tail_best

theorem score_three_strict (C E : Matrix (Fin 3) (Fin 3) ℝ)
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ) (hr : M.rank ≤ 2) :
    score (M+cross C E) < 6 :=
  strict_score_of strict_cut C E M hr

theorem ratio_three_strict : ∀ r ∈ channelRatios (Fin 3) 2, r < 6 :=
  ratios_strict score_three_strict

theorem residual_three_strict : ∀ r ∈ residuals (Fin 3) 2, 3 < r :=
  residuals_strict score_three_strict

theorem three_complete :
    F (Fin 3) 2 = 6 ∧ (∀ r ∈ scores (Fin 3) 2, r < 6) ∧
    sInf (residuals (Fin 3) 2) = 3 ∧ (∀ r ∈ residuals (Fin 3) 2, 3 < r) ∧
    (∀ r ∈ channelRatios (Fin 3) 2, r < 6) := by
  refine ⟨F_three_exact, ?_, residual_three_exact, residual_three_strict, ratio_three_strict⟩
  rintro _ ⟨C,E,M,hr,rfl⟩
  exact score_three_strict C E M hr

end ATG
