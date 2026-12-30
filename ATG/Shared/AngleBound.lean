import ATG.Shared.ScalarSpec

/-! An angular estimate by completion of squares. -/
namespace ATG.Shared

private theorem angle_square {x H A B Q R Y D : ℝ}
    (hunit : H^2 + A^2 + B^2 = 1)
    (hcost : Y*Q = (H-x*A)^2 + (1+x^2)*B^2) :
    (1+x^2+D*Y) * (Y*(R+D*H^2)-B^2) =
      ((1+x^2+D*Y)*H-x*(x*H+A))^2 + Y*((R+D)*x^2+(1+D*Y)*(R-Q)) := by
  linear_combination D*Y*x^2 * hunit + (1+D*Y) * hcost

/-- Bound the transverse component by the angular cost, including zero cost. -/
theorem angle_bound : AngleBound := by
  intro x H A B t Q R Y hunit ht _hQ hY hYR hcost hQt hQ1 hF
  let D := (t-R)/(1+t)
  change B^2 ≤ Y*(R+D*H^2)
  have hR := hY.trans hYR
  have hden : 0 < 1+t := by positivity
  have hDt : D*(1+t) = t-R := div_mul_cancel₀ _ hden.ne'
  -- Dropping the longitudinal square suffices whenever Q/(1+x²) is small.
  have coarse {c : ℝ} (hc : Q ≤ (1+x^2)*c) (hc' : c ≤ R+D*H^2) :
      B^2 ≤ Y*(R+D*H^2) := by
    have hU : 0 < 1+x^2 := by positivity
    apply le_of_mul_le_mul_left _ hU
    calc
      (1+x^2)*B^2 ≤ Y*Q := by rw [hcost]; exact le_add_of_nonneg_left (sq_nonneg _)
      _ ≤ Y*((1+x^2)*c) := mul_le_mul_of_nonneg_left hc hY
      _ = (1+x^2)*(Y*c) := by ring
      _ ≤ (1+x^2)*(Y*(R+D*H^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc' hY) hU.le
  rcases le_or_gt D 0 with hD | hD
  · apply coarse hQt
    have hH : H^2 ≤ 1 := by linarith only [hunit, sq_nonneg A, sq_nonneg B]
    linarith only [hDt, mul_le_mul_of_nonpos_left hH hD,
      mul_nonpos_of_nonpos_of_nonneg hD ht.le]
  rcases le_total 1 R with hR1 | hR1
  · apply coarse (c := 1) (by simpa using hQ1 hR1)
    exact hR1.trans (le_add_of_nonneg_right (mul_nonneg hD.le (sq_nonneg H)))
  -- Only the case D > 0, R ≤ 1 needs the completed square.
  have hbr : 0 ≤ (R+D)*x^2+(1+D*Y)*(R-Q) := by
    rcases le_total Q R with hQR | hQR
    · exact add_nonneg (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr hQR))
    have hmul : (1+D*R)*(R-Q) ≤ (1+D*Y)*(R-Q) :=
      mul_le_mul_of_nonpos_right (by gcongr) (sub_nonpos.mpr hQR)
    have hbrR : 0 ≤ (R+D)*x^2+(1+D*R)*(R-Q) := by
      apply nonneg_of_mul_nonneg_right _ hden
      have hfactor : (1+t)*((R+D)*x^2+(1+D*R)*(R-Q)) =
          (1+R)*(t*x^2+(1+t-R)*(R-Q)) := by
        linear_combination (x^2+R*(R-Q)) * hDt
      rw [hfactor]
      exact mul_nonneg (by positivity) (hF hR1)
    linarith only [hbrR, hmul]
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < 1+x^2+D*Y by positivity)
  rw [angle_square hunit hcost]
  exact add_nonneg (sq_nonneg _) (mul_nonneg hY hbr)

end ATG.Shared
