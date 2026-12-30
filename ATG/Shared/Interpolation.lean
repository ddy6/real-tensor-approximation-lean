import ATG.Shared.ScalarSpec

/-! Quadratic interpolation of the third scalar inequality. -/
namespace ATG.Shared
noncomputable section

private def interpPoly (k l s p w D u : ℝ) : ℝ :=
  let A := s - k*(1+l)*u
  let B := k*(2*l+w) - l*D - k*(1+l)*p*u
  let t := s - (1+u)*p
  t*(p*A) + (1+t-u)*(k*l*u-p*B)

set_option maxHeartbeats 800000 in
/-- With s and p fixed, the quadratic lies above its chord on [0,1].
Both endpoints have sign certificates in terms of w and D. -/
private theorem interpPoly_nonneg (l s p R : ℝ)
    (hl : 0 < l) (hk : 0 < 1-l) (hs : 0 < s) (hp : 0 < p)
    (hw : 0 ≤ s-1) (hD : 0 ≤ (1-l)*(s-1)-p*s) (hR : 0 ≤ R) (hR' : R ≤ 1) :
    0 ≤ interpPoly (1-l) l s p (s-1) ((1-l)*(s-1)-p*s) R := by
  let k := 1-l
  let w := s-1
  let D := k*w-p*s
  let F := interpPoly k l s p w D
  change 0 < k at hk
  change 0 ≤ w at hw
  change 0 ≤ D at hD
  change 0 ≤ F R
  have ht : 0 ≤ s-2*p := by
    apply nonneg_of_mul_nonneg_right _ hs
    rw [show s*(s-2*p) = w^2+1+2*l*w+2*D by unfold D w k; ring]
    positivity
  have h₁ : 0 ≤ F 1 := by
    have hid : F 1 = (s-2*p)*(k*l*(1-p)^2+p*l*(l+w+D)+k*p^2) := by
      unfold F interpPoly w k
      ring
    rw [hid]
    positivity
  have h₀ : 0 ≤ F 0 := by
    have hsp : 0 ≤ 1+s-p := by linarith only [ht, hp]
    have hid : s*F 0 = p*((1-2*l-l*w)^2 + l*w*(k^2+l^2+2*l*w+w^2) +
        D*(k^2+l^2+l*w+l*s*(1+s-p))) := by
      unfold F interpPoly D w k
      ring
    apply nonneg_of_mul_nonneg_right _ hs
    rw [hid]
    positivity
  have hid : F R = (1-R)*F 0 + R*F 1 + k*(l*(1+p)+(1+l)*p^3)*R*(1-R) := by
    unfold F interpPoly
    ring
  have hR₁ := sub_nonneg.mpr hR'
  rw [hid]
  positivity

/-- The small-R inequality at X = V-e. -/
theorem interpolate (l V M e : ℝ) (hl : 0 < l) (hl' : l ≤ 1/2)
    (hV : 0 < V) (hM : 0 ≤ M) (he : 0 < e) :
    let k := 1-l
    let T := 1+l*(V+M)
    let s := T+e
    let p := k*(l*V+e)/s
    let R := s*e/(k*(l*V+e))
    let t := T-p
    let Q := p*(2+V+k*M-e)
    R ≤ 1 → 0 ≤ t*(V-e)+(1+t-R)*(R-Q) := by
  intro k T s p R t Q hR'
  have hk : 0 < k := by unfold k; linarith only [hl']
  have hs : 0 < s := by unfold s T; positivity
  have hw : 0 ≤ s-1 := by
    unfold s T
    linarith only [he, mul_pos hl (add_pos_of_pos_of_nonneg hV hM)]
  have hp : 0 < p := by unfold p; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  have hps : p*s = k*(l*V+e) := div_mul_cancel₀ _ hs.ne'
  have hpR : p*R = e := by
    unfold p R
    field_simp
  have hD : k*(s-1)-p*s = k*l*M := by rw [hps]; unfold s T; ring
  have ht : s-(1+R)*p = t := by
    unfold s t
    linear_combination -hpR
  have hA : p*(s-k*(1+l)*R) = k*l*(V-e) := by
    linear_combination hps - k*(1+l)*hpR
  have hB : p*(k*(2*l+(s-1))-l*(k*(s-1)-p*s)-k*(1+l)*p*R) = k*l*Q := by
    rw [hD]
    unfold Q s T k
    linear_combination -(1-l)*(1+l)*p*hpR
  have h := interpPoly_nonneg l s p R hl hk hs hp hw
    (hD.symm ▸ (show 0 ≤ k*l*M by positivity)) hR hR'
  change 0 ≤ interpPoly k l s p (s-1) (k*(s-1)-p*s) R at h
  unfold interpPoly at h
  dsimp only at h
  rw [ht, hA, hB] at h
  apply nonneg_of_mul_nonneg_right _ (mul_pos hk hl)
  convert h using 1
  ring

end
end ATG.Shared
