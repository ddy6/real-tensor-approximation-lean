import ATG.Shared.ScalarSpec

/-! Scalar rank-one inverse estimates for the two output directions. -/
namespace ATG.Shared

private theorem weighted_square {t m b : ℝ} (ht : 0 < t) (hm : 0 ≤ m)
    (hb : b*t = m) (x u : ℝ) :
    2*m*x*u ≤ m*t*u^2 + b*x^2 := by
  apply le_of_mul_le_mul_left _ ht
  linear_combination mul_nonneg hm (sq_nonneg (t*u-x)) - x^2 * hb

/-- Complete the four diagonal squares and the remaining scalar square.
Here c is the coordinate in the subtracted rank-one direction. -/
private theorem dual_estimate {s R H A B a b : ℝ} (hs : 0 < s) (hR : 0 < R)
    (hu : H^2+A^2+B^2 = 1) (ha : a*(1+s) = 1+R) (hb : b*s = 1+R)
    (hJ : 0 < R+(1-a)*H^2) (z w u i j d c v : ℝ) :
    (1+R)*(2*v*(z*u+j+w*d) + 2*c*(H*u+A*i+B*j) - c^2 -
      (s*(u^2+d^2)+R*(i^2+j^2)+u^2+i^2+j^2)) ≤
    v^2*(1 + (a*z^2+b*w^2+(a*H*z+B)^2/(R+(1-a)*H^2))) := by
  have hm : 0 < 1+R := by positivity
  have h₁ := weighted_square (by positivity) hm.le ha (v*z+c*H) u
  have h₂ := weighted_square hm hm.le (one_mul _) (c*A) i
  have h₃ := weighted_square hm hm.le (one_mul _) (v+c*B) j
  have h₄ := weighted_square hs hm.le hb (v*w) d
  have h₅ := weighted_square hJ zero_le_one (inv_mul_cancel₀ hJ.ne') (v*(a*H*z+B)) c
  linear_combination h₁ + h₂ + h₃ + h₄ + h₅ + c^2 * hu

/-- Specializing the linear multiplier to the output avoids a division at zero. -/
private theorem resolvent {s R H A B a b : ℝ} (hs : 0 < s) (hR : 0 < R)
    (hu : H^2+A^2+B^2 = 1) (ha : a*(1+s) = 1+R) (hb : b*s = 1+R)
    (hJ : 0 < R+(1-a)*H^2) (z w u i j d : ℝ) :
    (1+R)*(2*(z*u+j+w*d)^2 -
      (s*(u^2+d^2)+R*(i^2+j^2)+u^2+i^2+j^2-(H*u+A*i+B*j)^2)) ≤
    (z*u+j+w*d)^2*(1 + (a*z^2+b*w^2+(a*H*z+B)^2/(R+(1-a)*H^2))) := by
  have h := dual_estimate hs hR hu ha hb hJ z w u i j d (H*u+A*i+B*j) (z*u+j+w*d)
  convert h using 1
  ring

theorem ray_form : RayForm := by
  intro s R z w H A B hR hRs hu a b h u i j d
  have hs := hR.trans_le hRs
  have ha : a*(1+s) = 1+R := div_mul_cancel₀ _ (by positivity)
  have hb : b*s = 1+R := div_mul_cancel₀ _ hs.ne'
  have ha' : a ≤ 1 := (div_le_iff₀ (by positivity : 0 < 1+s)).mpr (by linarith only [hRs])
  have hJ : 0 < R+(1-a)*H^2 :=
    add_pos_of_pos_of_nonneg hR (mul_nonneg (sub_nonneg.mpr ha') (sq_nonneg _))
  have hres := resolvent hs hR hu ha hb hJ z w u i j d
  have hm := mul_le_mul_of_nonneg_left (add_le_add_right h 1) (sq_nonneg (z*u+j+w*d))
  apply le_of_mul_le_mul_left _ (show 0 < 1+R by positivity)
  linear_combination hres + hm

theorem defect_bound : DefectBound := by
  intro r x y H A B u i j d hr hu hv h
  have hp : 0 ≤ u^2+i^2+j^2-(H*u+A*i+B*j)^2 := by
    have he : u^2+i^2+j^2-(H*u+A*i+B*j)^2 =
        (H*i-A*u)^2+(A*j-B*i)^2+(B*u-H*j)^2 := by
      linear_combination -(u^2+i^2+j^2) * hu
    rw [he]
    positivity
  have hout : 0 < (x*u+i+y*d)^2 := by
    linarith only [mul_pos hr hv, hp, h]
  have hres := resolvent hr hr (H := H) (A := B) (B := A)
    (by linarith only [hu]) (one_mul _) (div_mul_cancel₀ (1+r) hr.ne')
    (by simpa using hr) x y u j i d
  have hdual : 1+r ≤ 1 + (x^2+(1+r)/r*y^2+(H*x+A)^2/r) := by
    apply le_of_mul_le_mul_left _ hout
    simp only [one_mul, sub_self, zero_mul, add_zero] at hres
    linear_combination hres + (1+r) * h
  field_simp at hdual
  apply (div_le_iff₀ (by positivity : 0 < r+1)).mpr
  linear_combination hdual + (1+x^2) * hu

end ATG.Shared
