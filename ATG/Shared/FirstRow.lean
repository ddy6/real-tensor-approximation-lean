import ATG.Shared.RowSpec

/-! Bound the first block on the kernel of one output direction. -/
namespace ATG.Shared

private theorem cs_three (a b c u i j : ℝ) :
    (a*u+b*i+c*j)^2 ≤ (a^2+b^2+c^2)*(u^2+i^2+j^2) := by
  linear_combination sq_nonneg (a*i-b*u) + sq_nonneg (b*j-c*i) + sq_nonneg (c*u-a*j)

/-- On the rotated row the surviving output is the single square on the left.
The zero-defect and full-price cases do not need the scalar ray estimate. -/
private theorem first_scalar (ray : RayBound) (form : RayForm)
    (l V M e x z w H A B : ℝ)
    (hl : 0 < l) (hl' : l ≤ 1/2) (hV : 0 ≤ V) (hM : 0 ≤ M)
    (hxz : x^2+z^2 = V) (hunit : H^2+A^2+B^2 = 1) :
    let k := 1-l
    let r := 1+V+k*M-e
    let s := 1+l*(V+M)+e
    let R := s*e/(k*(l*V+e))
    0 < r → z^2+w^2+((H-x*A)^2+(1+x^2)*B^2)/(r+1) ≤ e →
    ∀ u i j d : ℝ, (z*u+j+w*d)^2+(H*u+(A*i+B*j))^2-(u^2+(i^2+j^2)) ≤
      s*(u^2+d^2)+min s R*(i^2+j^2) := by
  intro k r s R hr hdef u i j d
  have hk : 0 < k := by dsimp [k]; linarith only [hl']
  have hden : 0 < r+1 := by positivity
  have hterm : 0 ≤ ((H-x*A)^2+(1+x^2)*B^2)/(r+1) := by positivity
  have hzw : z^2+w^2 ≤ e := by linarith only [hdef, hterm]
  have he : 0 ≤ e := le_trans (by positivity) hzw
  have hs' : 1+e ≤ s := by
    dsimp [s]
    linarith only [mul_nonneg hl.le (add_nonneg hV hM)]
  have hs : 0 < s := by linarith only [hs', he]
  rcases he.eq_or_lt with he0 | he'
  · have hz : z = 0 := sq_eq_zero_iff.mp (by linarith only [hzw, he0, sq_nonneg z, sq_nonneg w])
    have hw : w = 0 := sq_eq_zero_iff.mp (by linarith only [hzw, he0, sq_nonneg z, sq_nonneg w])
    have hzero : (H-x*A)^2+(1+x^2)*B^2 ≤ 0*(r+1) := by
      apply (div_le_iff₀ hden).mp
      linarith only [hdef, he0, sq_nonneg z, sq_nonneg w]
    have hB : B = 0 := sq_eq_zero_iff.mp (by
      linarith only [hzero, sq_nonneg B, sq_nonneg (H-x*A), sq_nonneg (x*B)])
    have hpen := cs_three H A B u i 0
    rw [hunit, hB] at hpen
    have hprice : 0 ≤ min s R := le_min hs.le (by dsimp [R]; positivity)
    rw [hz, hw, hB]
    linarith only [hpen, mul_nonneg hs.le (add_nonneg (sq_nonneg u) (sq_nonneg d)),
      mul_nonneg hprice (add_nonneg (sq_nonneg i) (sq_nonneg j))]
  have hn : 0 < k*(l*V+e) := by positivity
  rcases le_total e (k*V) with hsmall | hlarge
  · have hV' : 0 < V := pos_of_mul_pos_right (he'.trans_le hsmall) hk.le
    have hR : 0 < R := div_pos (mul_pos hs he') hn
    have hRs : R ≤ s := by
      apply (div_le_iff₀ hn).mpr
      apply mul_le_mul_of_nonneg_left _ hs.le
      dsimp [k] at hsmall ⊢
      linear_combination l * hsmall
    have hbound := ray l V M e x z w H A B hl hl' hV' hM he' hsmall hxz hunit hdef
    have hform := form s R z w H A B hR hRs hunit hbound u i j d
    rw [min_eq_right hRs]
    linarith only [hform]
  · have hsR : s ≤ R := by
      apply (le_div_iff₀ hn).mpr
      apply mul_le_mul_of_nonneg_left _ hs.le
      dsimp [k] at hlarge ⊢
      linear_combination l * hlarge
    have hpen := cs_three H A B u i j
    rw [hunit] at hpen
    have hout := cs_three z 1 w u j d
    have hsize : z^2+1^2+w^2 ≤ s := by linarith only [hzw, hs']
    have hout' := hout.trans (mul_le_mul_of_nonneg_right hsize (by positivity))
    rw [min_eq_left hsR]
    linarith only [hout', hpen, mul_nonneg hs.le (sq_nonneg i)]

private theorem rot_sq {g h : ℝ} (hrot : g^2+h^2 = 1) (x y : ℝ) :
    (g*x+h*y)^2+(-h*x+g*y)^2 = x^2+y^2 := by
  linear_combination (x^2+y^2) * hrot

private theorem rot_dot {g h : ℝ} (hrot : g^2+h^2 = 1) (a b i j : ℝ) :
    (g*a+h*b)*(g*i+h*j)+(-h*a+g*b)*(-h*i+g*j) = a*i+b*j := by
  linear_combination (a*i+b*j) * hrot

theorem first_row (ray : RayBound) (form : RayForm) : FirstRow := by
  intro f r g h hgood htop hrot hdef X hkill
  obtain ⟨hb, hba, hab, hunit⟩ := hgood
  have hl : 0 < f.b^2 := by positivity
  have hl' : f.b^2 ≤ 1/2 := by
    linarith only [hab, pow_le_pow_left₀ hb.le hba 2]
  have hk : 1-f.b^2 = f.a^2 := by linarith only [hab]
  have hV : 0 ≤ f.V := by unfold Data.V; positivity
  have hM : 0 ≤ f.M := by unfold Data.M; positivity
  have hr : 0 < r := by
    have hC : 0 < f.C := by unfold Data.C; positivity
    linarith only [hC, htop]
  have hr' : 1+f.V+(1-f.b^2)*f.M-(f.W-r) = r := by rw [hk]; unfold Data.W; ring
  have hs : 1+f.b^2*(f.V+f.M)+(f.W-r) = f.C-r := by
    unfold Data.C Data.W
    linear_combination f.M * hab
  have hrotunit : f.H^2+(g*f.A+h*f.B)^2+(-h*f.A+g*f.B)^2 = 1 := by
    rw [add_assoc, rot_sq hrot, ← add_assoc, hunit]
  let u := X 0
  let i := f.a*X 1
  let j := X 3
  let d := X 5
  have hout : (f.out1 f.a u i d)^2+(f.out2 f.a u j d)^2 =
      ((-h*f.v+g*f.u)*u+(-h*i+g*j)+f.a*(-h*f.m+g*f.n)*d)^2 := by
    change g*f.out1 f.a u i d + h*f.out2 f.a u j d = 0 at hkill
    rw [← rot_sq hrot, hkill, zero_pow (by decide : 2 ≠ 0), zero_add]
    unfold Data.out1 Data.out2
    congr 1
    ring
  have hscalar := first_scalar ray form (f.b^2) f.V f.M (f.W-r)
    (g*f.v+h*f.u) (-h*f.v+g*f.u) (f.a*(-h*f.m+g*f.n)) f.H
    (g*f.A+h*f.B) (-h*f.A+g*f.B) hl hl' hV hM (rot_sq hrot f.v f.u) hrotunit
    (by rw [hr']; exact hr) (by rw [hr']; exact hdef) u (g*i+h*j) (-h*i+g*j) d
  rw [rot_sq hrot i j, rot_dot hrot, hs, hk] at hscalar
  change f.block f.a u i j d ≤ (f.C-r)*(u^2+d^2)+f.price r*(i^2+j^2)
  unfold Data.block Data.price
  rw [hout, add_assoc (f.H*u), add_assoc (u^2)]
  exact hscalar

end ATG.Shared
