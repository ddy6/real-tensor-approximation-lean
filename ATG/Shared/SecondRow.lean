import ATG.Shared.RowSpec

/-! Bound the second block with the share of the p coefficient left by the first. -/
namespace ATG.Shared

/-- Weighted Cauchy for adding a multiple of a fixed vector. Keeping the
coefficient constraint in product form includes the case of zero slack. -/
private theorem weighted_pair (E D s c q x y z t p : ℝ)
    (hE : 0 < E) (hD : 0 ≤ D) (hs : s = E+D) (hc : 0 ≤ c)
    (hxy : x^2+y^2 ≤ E*q) (hzt : s*(z^2+t^2) ≤ D*c) :
    (z*p+x)^2+(t*p+y)^2 ≤ s*q+c*p^2 := by
  subst s
  rcases hD.eq_or_lt with hzero | hpos
  · subst D
    rw [add_zero, zero_mul] at hzt
    have hsum := nonpos_of_mul_nonpos_right hzt hE
    have hz : z = 0 := sq_eq_zero_iff.mp (by linarith only [hsum, sq_nonneg t, sq_nonneg z])
    have ht : t = 0 := sq_eq_zero_iff.mp (by linarith only [hsum, sq_nonneg t, sq_nonneg z])
    simp only [hz, ht, zero_mul, zero_add, add_zero]
    exact hxy.trans (le_add_of_nonneg_right (mul_nonneg hc (sq_nonneg p)))
  · apply (mul_le_mul_iff_right₀ (mul_pos hE hpos)).mp
    linear_combination (D*(E+D)) * hxy + (E*p^2) * hzt +
      sq_nonneg (D*x-E*z*p) + sq_nonneg (D*y-E*t*p)

theorem second_row : SecondRow := by
  intro f r hf hr p i j d
  obtain ⟨_, _, hab, hunit⟩ := hf
  let E := 1+f.b^2*f.M
  let D := f.b^2*f.V+(f.W-r)
  let s := f.C-r
  have hV : 0 ≤ f.V := by unfold Data.V; positivity
  have hM : 0 ≤ f.M := by unfold Data.M; positivity
  have he := sub_nonneg.mpr hr
  have hE : 0 < E := by dsimp [E]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hs : s = E+D := by
    dsimp [s, E, D, Data.C, Data.W]
    linear_combination -f.M * hab
  have hs0 : 0 ≤ s := hs.symm ▸ add_nonneg hE.le hD
  have hc : 0 ≤ s-f.a^2*f.price r := by
    have hmin : f.price r ≤ s := min_le_left _ _
    have ha : f.a^2 ≤ 1 := by linarith only [hab, sq_nonneg f.b]
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hmin (sq_nonneg _)).trans
      (mul_le_of_le_one_left hs0 ha))
  have hprice : f.price r*(f.a^2*D) ≤ s*(f.W-r) := by
    rcases (mul_nonneg (sq_nonneg f.a) hD).eq_or_lt with hz | hp
    · rw [← hz, mul_zero]
      exact mul_nonneg hs0 he
    · exact (le_div_iff₀ hp).mp (min_le_right _ _)
  have hzt : s*((f.b*f.v)^2+(f.b*f.u)^2) ≤ D*(s-f.a^2*f.price r) := by
    rw [mul_pow, mul_pow, ← mul_add]
    change s*(f.b^2*f.V) ≤ _
    dsimp [D] at hprice ⊢
    linear_combination hprice
  have hxy : (i+f.b*f.m*d)^2+(j+f.b*f.n*d)^2 ≤ E*(i^2+j^2+d^2) := by
    dsimp [E, Data.M]
    linear_combination sq_nonneg (d-f.b*f.m*i-f.b*f.n*j) +
      sq_nonneg (f.b*f.m*j-f.b*f.n*i)
  have hout := weighted_pair E D s _ _ _ _ _ _ p hE hD hs hc hxy hzt
  have hpen : (f.H*(f.b*p)+f.A*i+f.B*j)^2 ≤ (f.b*p)^2+i^2+j^2 := by
    linear_combination ((f.b*p)^2+i^2+j^2) * hunit + sq_nonneg (f.H*i-f.A*(f.b*p)) +
      sq_nonneg (f.A*j-f.B*i) + sq_nonneg (f.B*(f.b*p)-f.H*j)
  unfold Data.block Data.out1 Data.out2
  dsimp [s] at hout
  linear_combination hout + hpen

end ATG.Shared
