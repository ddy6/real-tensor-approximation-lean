import ATG.Shared.ScalarSpec

/-! The scalar Rayleigh bound for the perpendicular output.
The defect hypothesis may have slack. -/
namespace ATG.Shared

/-- Weighted Cauchy, allowing either the second weight or its budget to vanish. -/
private theorem ray_cauchy {u J c d z B Y : ℝ}
    (hc : 0 < c) (hd : 0 ≤ d) (hY : 0 ≤ Y)
    (hcap : c*J-u^2 = c*d) (hB : B^2 ≤ Y*d) :
    (u*z+B)^2 ≤ J*(c*z^2+Y) := by
  rcases hY.eq_or_lt with h | h
  · rw [← h, zero_mul] at hB
    have hzero := sq_eq_zero_iff.mp (le_antisymm hB (sq_nonneg B))
    rw [← h, hzero, add_zero, add_zero, mul_pow]
    have hn : 0 ≤ c*J-u^2 := hcap.symm ▸ mul_nonneg hc.le hd
    linarith only [mul_nonneg hn (sq_nonneg z)]
  · apply le_of_mul_le_mul_left _ (mul_pos hc h)
    have hb : c*B^2 ≤ Y*(c*J-u^2) := by
      rw [hcap, mul_left_comm Y]
      exact mul_le_mul_of_nonneg_left hB hc.le
    linear_combination (c*z^2+Y) * hb + sq_nonneg (Y*u-c*z*B)

private theorem ray_cost {a b c d R H z w B Y J : ℝ}
    (hJ : 0 < J) (hc : 0 < c) (hd : 0 ≤ d) (hY : 0 ≤ Y)
    (hcap : c*J-(a*H)^2 = c*d) (hB : B^2 ≤ Y*d)
    (hcost : (a+c)*z^2+b*w^2+Y ≤ R) :
    a*z^2+b*w^2+(a*H*z+B)^2/J ≤ R := by
  have h : (a*H*z+B)^2/J ≤ c*z^2+Y := by
    rw [div_le_iff₀ hJ, mul_comm (c*z^2+Y)]
    exact ray_cauchy hc hd hY hcap hB
  linarith only [h, hcost]

/-- In the large-defect range the two quadratic coefficients agree after
Cauchy. The remaining cost is at most 1/R. -/
private theorem ray_large {a b s e R z w H A B : ℝ}
    (hs : 0 < s) (hR : 0 < R) (ha : 0 < a)
    (ha' : a*(1+s) = 1+R) (hb' : b*s = 1+R)
    (hJ : 0 < R+(1-a)*H^2) (hunit : H^2+A^2+B^2 = 1)
    (hdef : z^2+w^2 ≤ e) (hlarge : s ≤ R*(s-e)) :
    a*z^2+b*w^2+(a*H*z+B)^2/(R+(1-a)*H^2) ≤ R := by
  have hcs : (b-a)*s = a := by linarith only [ha', hb']
  have hc : 0 < b-a := pos_of_mul_pos_left (hcs.symm ▸ ha : 0 < (b-a)*s) hs.le
  have hb : 0 < b := by linarith only [hc, ha]
  have hid : (b-a)*(1-a+R) = a^2 := by
    rw [show 1-a+R = a*s by linarith only [ha']]
    linear_combination a * hcs
  apply ray_cost (c := b-a) (d := R*(1-H^2)) (Y := 1/R) hJ hc
  · exact mul_nonneg hR.le (by linarith only [hunit, sq_nonneg A, sq_nonneg B])
  · positivity
  · linear_combination H^2 * hid
  · rw [← mul_assoc, one_div, inv_mul_cancel₀ hR.ne', one_mul]
    linarith only [hunit, sq_nonneg A]
  · have hbound : b*e+1/R ≤ R := by
      apply le_of_mul_le_mul_left _ (mul_pos hs hR)
      have hcancel : 1/R*R = 1 := div_mul_cancel₀ _ hR.ne'
      linear_combination (1+R) * hlarge + R*e * hb' + s * hcancel
    linarith only [hbound, mul_le_mul_of_nonneg_left hdef hb.le]

/-- In the small-defect range use the angular estimate. The weight c is
1/p-a, so c+a covers both quadratic terms before applying Cauchy. -/
private theorem ray_small {a b s e R z w H B p t Y : ℝ}
    (hs : 0 < s) (hR : 0 < R) (ha : 0 < a)
    (ha' : a*(1+s) = 1+R) (hb' : b*s = 1+R)
    (hJ : 0 < R+(1-a)*H^2) (hH : H^2 ≤ 1)
    (hp : 0 < p) (ht : 0 < t) (hY : 0 ≤ Y)
    (hpR : p*R = e) (hst : s = t+p+e)
    (hdef : z^2+w^2+p*Y ≤ e)
    (hB : B^2 ≤ Y*(R+(t-R)/(1+t)*H^2)) :
    a*z^2+b*w^2+(a*H*z+B)^2/(R+(1-a)*H^2) ≤ R := by
  let c := 1/p-a
  let D := (t-R)/(1+t)
  have hpc : p*(a+c) = 1 := by
    dsimp [c]
    rw [add_sub_cancel, one_div, mul_inv_cancel₀ hp.ne']
  have hba : a < b := by
    apply lt_of_mul_lt_mul_right _ hs.le
    linarith only [ha, ha', hb']
  have hbc : b ≤ a+c := by
    apply le_of_mul_le_mul_left _ hp
    rw [hpc]
    apply le_of_mul_le_mul_right _ hs
    linear_combination p * hb' + hpR - hst + ht.le
  have hc : 0 < c := by linarith only [hba, hbc]
  have hD : (1+t)*D = t-R := mul_div_cancel₀ _ (by positivity)
  have hcoef : c*(1-a)-a^2 = c*D := by
    have hpc' : p*c*(1+s) = 1+t := by
      linear_combination (1+s) * hpc - p * ha' - hpR + hst
    have haux : c*(1+R) = a*(a+c)*(1+t) := by
      apply mul_left_cancel₀ hp.ne'
      linear_combination -p*c * ha' + a * hpc' - a*(1+t) * hpc
    apply mul_left_cancel₀ (show 1+t ≠ 0 by positivity)
    linear_combination haux - c * hD
  have hd : 0 ≤ R+D*H^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+t by positivity)
    have h₁ : 0 ≤ R*(1+t)*(1-H^2) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hH)
    have h₂ : 0 ≤ t*(1+R)*H^2 := by positivity
    linear_combination h₁ + h₂ - H^2 * hD
  refine ray_cost hJ hc hd hY ?_ hB ?_
  · linear_combination H^2 * hcoef
  · have hbound : (a+c)*(z^2+w^2)+Y ≤ R := by
      apply le_of_mul_le_mul_left _ hp
      linear_combination hdef + (z^2+w^2) * hpc - hpR
    linarith only [hbound, mul_le_mul_of_nonneg_right hbc (sq_nonneg w)]

/-- The polynomial and angular inequalities imply the scalar Rayleigh bound. -/
theorem ray_bound (poly : PolyBounds) (angle : AngleBound) : RayBound := by
  intro l V M e x z w H A B hl hl' hV hM he heV hxz hunit k r s R a b hdef
  let T := 1+l*(V+M)
  let p := k*(l*V+e)/s
  let E := (H-x*A)^2+(1+x^2)*B^2
  let q := 2+V+k*M-e
  have hk : 0 < k := by dsimp [k]; linarith only [hl']
  have hk' : k ≤ 1 := by dsimp [k]; linarith only [hl]
  have heV' : e ≤ V := heV.trans (mul_le_of_le_one_left hV.le hk')
  have hq : 0 < q := by
    dsimp [q]
    linarith only [heV', mul_nonneg hk.le hM]
  have hE : 0 ≤ E := by dsimp [E]; positivity
  rw [show r+1 = q by dsimp [r, q]; ring] at hdef
  change z^2+w^2+E/q ≤ e at hdef
  have hzw : z^2+w^2 ≤ e := by linarith only [hdef, div_nonneg hE hq.le]
  have hT : 1 ≤ T := le_add_of_nonneg_right (by positivity)
  have hs : 0 < s := by change 0 < T+e; linarith only [he, hT]
  have hn : 0 < k*(l*V+e) := by positivity
  have hp : 0 < p := div_pos hn hs
  have hR : 0 < R := div_pos (mul_pos hs he) hn
  have hRs : R ≤ s := by
    apply (div_le_iff₀ hn).mpr
    apply mul_le_mul_of_nonneg_left _ hs.le
    change e ≤ (1-l)*(l*V+e)
    linear_combination l * heV
  have ha : 0 < a := by dsimp [a]; positivity
  have ha' : a*(1+s) = 1+R := div_mul_cancel₀ _ (by positivity)
  have hb' : b*s = 1+R := div_mul_cancel₀ _ hs.ne'
  have ha1 : a ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 1+s)).mpr
    linarith only [hRs]
  have hJ : 0 < R+(1-a)*H^2 :=
    add_pos_of_pos_of_nonneg hR (mul_nonneg (sub_nonneg.mpr ha1) (sq_nonneg H))
  rcases le_total (k*V) (e*(1+V+M)) with hlarge | hsmall
  · apply ray_large hs hR ha ha' hb' hJ hunit hzw
    have ht : k*(l*V+e) ≤ e*(s-e) := by
      change (1-l)*(l*V+e) ≤ e*(1+l*(V+M)+e-e)
      linear_combination l * hlarge
    rw [show R = s*e/(k*(l*V+e)) from rfl, div_mul_eq_mul_div, le_div_iff₀ hn, mul_assoc]
    exact mul_le_mul_of_nonneg_left ht hs.le
  · let t := T-p
    let Q := p*q
    let Y := E/Q
    have hp1 : p < 1 := by
      apply (div_lt_iff₀ hs).mpr
      have hle := mul_le_of_le_one_left (show 0 ≤ l*V+e by positivity) hk'
      change k*(l*V+e) < 1*(1+l*(V+M)+e)
      linarith only [hle, mul_nonneg hl.le hM]
    have ht : 0 < t := sub_pos.mpr (hp1.trans_le hT)
    have hpR : p*R = e := by
      change k*(l*V+e)/s * (s*e/(k*(l*V+e))) = e
      field_simp
    have hQ : 0 < Q := mul_pos hp hq
    have hY : 0 ≤ Y := div_nonneg hE hQ.le
    have hYQ : Y*Q = E := div_mul_cancel₀ _ hQ.ne'
    have hdef' : z^2+w^2+p*Y ≤ e := by
      have hid : p*Y = E/q := by
        rw [eq_div_iff hq.ne', mul_comm p, mul_assoc]
        exact hYQ
      rwa [hid]
    have hYR : Y ≤ R := by
      apply le_of_mul_le_mul_left _ hp
      linarith only [hdef', hpR, sq_nonneg z, sq_nonneg w]
    have hX : V-e ≤ x^2 := by linarith only [hxz, hzw, sq_nonneg w]
    obtain ⟨h₁, h₂, h₃⟩ := poly l V M e (x^2) hl hl' hV hM he hsmall hX
    have hB := angle x H A B t Q R Y hunit ht hQ hY hYR hYQ h₁ h₂ h₃
    have hH : H^2 ≤ 1 := by linarith only [hunit, sq_nonneg A, sq_nonneg B]
    exact ray_small hs hR ha ha' hb' hJ hH hp ht hY hpR
      (show T+e = T-p+p+e by ring) hdef' hB

end ATG.Shared
