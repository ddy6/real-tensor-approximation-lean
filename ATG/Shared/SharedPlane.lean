import ATG.Shared.SecondRow
import ATG.Shared.SignBounds
import ATG.Shared.AngleBound
import ATG.Shared.RayBound
import ATG.Shared.Resolvent
import ATG.Shared.TopBound
import ATG.Shared.FirstRow
import ATG.Shared.PlaneBound

/-! Combining the estimates on a maximizing output and its orthogonal line. -/
namespace ATG.Shared

theorem scalar_ray : RayBound := ray_bound poly_bounds angle_bound

theorem other_row (second : SecondRow) : OtherRow := by
  intro f r g h hf hc hg hd X hx
  have hm : 0 ≤ f.M := by unfold Data.M; positivity
  have hv : 0 ≤ f.V := by unfold Data.V; positivity
  have hC : 0 < f.C := by unfold Data.C; positivity
  have hr : 0 < r := by linarith only [hc,hC]
  have hw : r ≤ f.W := by
    apply sub_nonneg.mp
    exact le_trans (by positivity) hd
  have hs : 0 ≤ f.C-r := by
    have he : f.C = f.W + f.T := by
      unfold Data.C Data.W Data.T
      linear_combination -f.M * hf.2.2.1
    have ht : 0 ≤ f.T := by unfold Data.T; positivity
    linarith only [he,ht,hw]
  have hu := first_row scalar_ray ray_form f r g h hf hc hg hd X hx
  have hv' := second f r hf hw (X 1) (X 2) (X 4) (X 6)
  have hp : f.price r ≤ f.C-r := min_le_left _ _
  unfold Data.qual size
  linarith only [hu, hv', mul_le_mul_of_nonneg_right hp (sq_nonneg (X 3)),
    mul_nonneg hs (sq_nonneg (X 7))]

theorem shared_plane_of (second : SecondRow) : PlaneBound :=
  plane_bound (top_bound defect_bound) (other_row second)

theorem shared_plane : PlaneBound := shared_plane_of second_row

end ATG.Shared
