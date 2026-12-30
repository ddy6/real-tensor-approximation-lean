import ATG.Shared.SharedPlane
import ATG.Shared.TraceInput
import ATG.Shared.CapInput
import ATG.Shared.Updated
import ATG.Shared.ColumnInput
import ATG.Shared.ResponseForm
import ATG.Shared.ScoreExpansion
import ATG.Shared.NormalHead
import ATG.Shared.FactorP
import ATG.Shared.CutScore

/-! All estimates for the normalized head and the retained-column split. -/
namespace ATG.Shared

theorem shared_update : Updated := updated trace_input cap_input

theorem shared_column : ColumnInput := column_input shared_plane

theorem shared_response : ResponseBound := response_bound shared_update shared_column

theorem shared_head : NormalHead :=
  normal_head shared_update shared_column response_form score_expansion

theorem shared_cut : CutScore := cut_score factor_P shared_head

end ATG.Shared
