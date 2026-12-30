import ATG.Shared.Projected
import ATG.Shared.Diagonal
import ATG.Shared.SkewCoords
import ATG.Shared.ChangeBasis
import ATG.Shared.GeneralScore
import ATG.Approximation

/-! Exact value for real, unrestricted factors of size three. -/
namespace ATG
open Matrix Compression

theorem Shared.projected_score : Shared.GeneralScore :=
  Shared.general_score Shared.change_basis
    (Shared.diagonal_score Shared.change_basis Shared.skew_coords Shared.shared_cut)

/-- No assumption on the ranks, signs, bases, or norms of the crossed factors. -/
theorem F_three_exact : F (Fin 3) 2 = 6 :=
  Shared.equality_of_general Shared.projected_score

theorem residual_three_exact : sInf (residuals (Fin 3) 2) = 3 := by
  have he := F_eq_dim_sub_inf (Fin 3) 2
  rw [F_three_exact] at he
  norm_num at he
  linarith

theorem sextic_four_nonneg : ∀ z ∈ sexticDomain, 0 ≤ sextic 4 z.1 z.2 :=
  F_three_iff_sextic_nonneg.mp F_three_exact

end ATG
