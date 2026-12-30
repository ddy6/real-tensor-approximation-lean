import ATG.Shared.Interpolation

/-! Signs for the two elementary cases and reduction to interpolation on [0,1]. -/
namespace ATG.Shared

set_option maxHeartbeats 1600000

private theorem elementary (l V M e : ℝ) (hl : 0 < l) (hl' : l ≤ 1/2)
    (hV : 0 < V) (hM : 0 ≤ M) (he : 0 < e) (hh : e*(1+V+M) ≤ (1-l)*V) :
    let k := 1-l
    let T := 1+l*(V+M)
    let s := T+e
    let p := k*(l*V+e)/s
    let R := s*e/(k*(l*V+e))
    let t := T-p
    let Q := p*(2+V+k*M-e)
    0 < t ∧ Q ≤ (1+(V-e))*t ∧ (1 ≤ R → Q ≤ 1+(V-e)) := by
  intro k T s p R t Q
  have hk : 0 < k := by unfold k; linarith
  have hk1 : k ≤ 1 := by unfold k; linarith
  have hk2 : 0 ≤ 1-k^2 := by nlinarith
  have heb : e ≤ k := by
    apply le_of_mul_le_mul_right _ hV
    change e * V ≤ (1-l)*V
    linarith only [hh, he, mul_nonneg he.le hM]
  have he1 := heb.trans hk1
  have hs : 0 < s := by unfold s T; positivity
  have hp : 0 < p := by unfold p; positivity
  have hp1 : p < 1 := by
    unfold p
    rw [div_lt_iff₀ hs, one_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) hk1)
      (by unfold s T; linarith only [mul_nonneg hl.le hM])
  have ht : 0 < t := by unfold t T; linarith only [hp1, mul_nonneg hl.le (add_nonneg hV.le hM)]
  let U := 1+(V-e)
  have hu : V ≤ U := by unfold U; linarith only [he1]
  have hu' := hV.trans_le hu
  have hv : 0 ≤ 2*U-k^2*V := by linarith only [mul_nonneg hk2 hV.le,hu,hV]
  have hg : 0 ≤ k*V-e*(1+V+M) := sub_nonneg.mpr hh
  have hps : p*s = k*(l*V+e) := div_mul_cancel₀ _ hs.ne'
  have hsu : s*(U*t-Q) =
      (1-e)^2+(k*V-e*(1+V+M))+l^2*V+l*e+(1-k^2)*e*M+
        l*M*(2*U-k^2*V)+U*(2*l^2*V+l^2*(V+M)^2+e*l*(V+M+2)) := by
    unfold t Q U
    unfold s T k at hps ⊢
    linear_combination (-(1+(V-e))-(2+V+(1-l)*M-e)) * hps
  refine ⟨ht, sub_nonneg.mp (nonneg_of_mul_nonneg_right ?_ hs), ?_⟩
  · rw [hsu]
    positivity
  intro hR
  have hr : R*p = e := by unfold R p; field_simp
  have hid : k*U-R*Q = (k-e)*(1-e)+(k*V-e*(1+V+M))+l*e*M := by
    unfold Q
    rw [← mul_assoc, hr]
    unfold U k
    ring
  have hQ : 0 ≤ Q := by
    apply mul_nonneg hp.le
    linarith only [hu', mul_nonneg hk.le hM, show U = 1+(V-e) from rfl]
  have hR' : R*Q ≤ k*U := by
    apply sub_nonneg.mp
    rw [hid]
    exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr heb) (sub_nonneg.mpr he1)) hg)
      (by positivity)
  exact (le_mul_of_one_le_left hQ hR).trans (hR'.trans (mul_le_of_le_one_left hu'.le hk1))


theorem poly_bounds : PolyBounds := by
  intro l V M e X hl hl' hV hM he hh hX k T s p R t Q
  obtain ⟨ht,h₁,h₂⟩ := elementary l V M e hl hl' hV hM he hh
  refine ⟨h₁.trans (mul_le_mul_of_nonneg_right (add_le_add_left hX _) ht.le), ?_, ?_⟩
  · intro hR
    exact (h₂ hR).trans (add_le_add_left hX _)
  intro hR
  exact (interpolate l V M e hl hl' hV hM he hR).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hX ht.le) _)

end ATG.Shared
