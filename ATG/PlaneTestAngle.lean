import ATG.PlaneTest

/-! A two-direction angle estimate for the crossed-factor overlaps. -/
namespace ATG.PTest
open Matrix Finset
noncomputable section

theorem dot_sq_bound (x y : Vec) : (x ⬝ᵥ y)^2 ≤ (x ⬝ᵥ x)*(y ⬝ᵥ y) := by
  simpa only [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ x y

theorem N_pos (c x : Vec) (hc : ∀ i, 0 < c i) (hx : x ⬝ᵥ x = 1) : 0 < N c x := by
  refine lt_of_le_of_ne ?_ ?_
  · unfold N dotProduct
    exact sum_nonneg fun _ _ => mul_self_nonneg _
  intro hz
  have hcz : diagonal c *ᵥ x = 0 := dotProduct_self_eq_zero.mp hz.symm
  have hx0 : x = 0 := by
    ext i
    have h := congrFun hcz i
    rw [mulVec_diagonal, Pi.zero_apply] at h
    exact (mul_eq_zero.mp h).resolve_left (hc i).ne'
  rw [hx0, zero_dotProduct] at hx
  exact zero_ne_one hx

private theorem perpendicular_gram (x v w : Vec) (hw : 0 < w ⬝ᵥ w) :
    ((w ⬝ᵥ w)*(x ⬝ᵥ v) - (x ⬝ᵥ w)*(v ⬝ᵥ w))^2 ≤
      ((w ⬝ᵥ w)*(x ⬝ᵥ x) - (x ⬝ᵥ w)^2) * ((w ⬝ᵥ w)*(v ⬝ᵥ v) - (v ⬝ᵥ w)^2) := by
  have h := dot_sq_bound ((w ⬝ᵥ w) • x - (x ⬝ᵥ w) • w)
    ((w ⬝ᵥ w) • v - (v ⬝ᵥ w) • w)
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm w x, dotProduct_comm w v] at h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hw)
  linarith only [h]

/-- Cauchy–Schwarz for the quadratic form with coefficients z-g on the
orthogonal complement of w, and z on its span. -/
private theorem weighted_dot (x v w : Vec) (hw : 0 < w ⬝ᵥ w)
    {g z : ℝ} (hg : 0 ≤ g) (hgz : g ≤ z) :
    (z-g)*z*(w ⬝ᵥ w)^2*(x ⬝ᵥ v)^2 ≤
      ((z-g)*(w ⬝ᵥ w)*(x ⬝ᵥ x) + g*(x ⬝ᵥ w)^2) *
      (z*(w ⬝ᵥ w)*(v ⬝ᵥ v) - g*(v ⬝ᵥ w)^2) := by
  have h := dot_sq_bound (((z-g)*(v ⬝ᵥ w)) • x - (z*(x ⬝ᵥ w)) • v) w
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm v x] at h
  have h₁ := mul_le_mul_of_nonneg_left (perpendicular_gram x v w hw)
    (mul_nonneg (sub_nonneg.mpr hgz) (hg.trans hgz))
  linarith only [h,h₁]

/-- Orthogonality of x,y bounds the second squared overlap by the
unused part of the first projection. -/
private theorem unused (x y w : Vec) (hx : 0 < x ⬝ᵥ x) (hy : 0 < y ⬝ᵥ y)
    (hw : 0 < w ⬝ᵥ w) (hxy : x ⬝ᵥ y = 0) :
    (y ⬝ᵥ w)^2 / ((y ⬝ᵥ y)*(w ⬝ᵥ w)) ≤ 1 - (x ⬝ᵥ w)^2 / ((x ⬝ᵥ x)*(w ⬝ᵥ w)) := by
  have h := dot_sq_bound y ((x ⬝ᵥ x) • w - (x ⬝ᵥ w) • x)
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm y x, dotProduct_comm w x, hxy] at h
  field_simp
  apply le_of_mul_le_mul_left _ hx
  linarith only [h]

private theorem angle_bound_strict (x y v w : Vec)
    (hx : 0 < x ⬝ᵥ x) (hy : 0 < y ⬝ᵥ y) (hv : 0 < v ⬝ᵥ v) (hw : 0 < w ⬝ᵥ w)
    (hxy : x ⬝ᵥ y = 0)
    (d g z : ℝ) (hd : 0 ≤ d) (hg : 0 ≤ g) (hgz : g < z)
    (hdet : d*g*(1-(v ⬝ᵥ w)^2/((v ⬝ᵥ v)*(w ⬝ᵥ w))) ≤ (z-d)*(z-g)) :
    d*((x ⬝ᵥ v)^2/((x ⬝ᵥ x)*(v ⬝ᵥ v))) + g*((y ⬝ᵥ w)^2/((y ⬝ᵥ y)*(w ⬝ᵥ w))) ≤ z := by
  have hz : 0 < z := hg.trans_lt hgz
  have hh : 0 < z-g := sub_pos.mpr hgz
  have ha : d*(z*(w ⬝ᵥ w)*(v ⬝ᵥ v)-g*(v ⬝ᵥ w)^2) ≤
      (z-g)*z*(v ⬝ᵥ v)*(w ⬝ᵥ w) := by
    field_simp at hdet
    linarith only [hdet]
  have hb := mul_le_mul_of_nonneg_right ha
    (show 0 ≤ (z-g)*(w ⬝ᵥ w)*(x ⬝ᵥ x)+g*(x ⬝ᵥ w)^2 by positivity)
  have hc := mul_le_mul_of_nonneg_left (weighted_dot x v w hw hg hgz.le) hd
  have hd' : d*((x ⬝ᵥ v)^2/((x ⬝ᵥ x)*(v ⬝ᵥ v))) ≤
      z-g + g*((x ⬝ᵥ w)^2/((x ⬝ᵥ x)*(w ⬝ᵥ w))) := by
    field_simp
    apply le_of_mul_le_mul_left _ (show 0 < (z-g)*z*(w ⬝ᵥ w) by positivity)
    linarith only [hb,hc]
  linarith only [hd',mul_le_mul_of_nonneg_left (unused x y w hx hy hw hxy) hg]

theorem angle_bound (x y v w : Vec)
    (hx : 0 < x ⬝ᵥ x) (hy : 0 < y ⬝ᵥ y) (hv : 0 < v ⬝ᵥ v) (hw : 0 < w ⬝ᵥ w)
    (hxy : x ⬝ᵥ y = 0)
    (d g z : ℝ) (hd : 0 ≤ d) (hg : 0 ≤ g) (hdz : d ≤ z) (hgz : g ≤ z)
    (hdet : d*g*(1-(v ⬝ᵥ w)^2/((v ⬝ᵥ v)*(w ⬝ᵥ w))) ≤ (z-d)*(z-g)) :
    d*((x ⬝ᵥ v)^2/((x ⬝ᵥ x)*(v ⬝ᵥ v))) + g*((y ⬝ᵥ w)^2/((y ⬝ᵥ y)*(w ⬝ᵥ w))) ≤ z := by
  by_contra! hlt
  obtain ⟨z',hz,hz'⟩ := exists_between hlt
  have hdet' := hdet.trans (mul_le_mul (sub_le_sub_right hz.le d)
    (sub_le_sub_right hz.le g) (sub_nonneg.mpr hgz) (sub_nonneg.mpr (hdz.trans hz.le)))
  exact hz'.not_ge (angle_bound_strict x y v w hx hy hv hw hxy d g z' hd hg
    (hgz.trans_lt hz) hdet')

/-- All angle and squared overlap hypotheses used in the two-regime
estimate. The final implication also holds at a singular endpoint of the
two-by-two test, by applying the strict estimate at every larger bound. -/
theorem overlap_data (c e : Vec) (U W : Mat) (x y : Vec)
    (hc : ∀ i, 0 < c i) (he : ∀ i, 0 < e i)
    (hU : Uᵀ * U = 1) (hW : Wᵀ * W = 1)
    (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (hcx : (diagonal c *ᵥ x) ⬝ᵥ (diagonal c *ᵥ y) = 0) :
    0 < p2 c e U x ∧ 0 < p2 c e U y ∧
    0 ≤ rho e U x y ∧ rho e U x y ≤ 1 ∧
    (val c e U W x)^2 ≤ p2 c e U x ∧ (val c e U W y)^2 ≤ p2 c e U y ∧
    ∀ d g z : ℝ, 0 ≤ d → 0 ≤ g → d ≤ z → g ≤ z →
      d*g*(1-rho e U x y) ≤ (z-d)*(z-g) →
      d*((val c e U W x)^2/p2 c e U x) + g*((val c e U W y)^2/p2 c e U y) ≤ z := by
  let X := diagonal c *ᵥ x
  let Y := diagonal c *ᵥ y
  let v := diagonal e *ᵥ (U *ᵥ x)
  let w := diagonal e *ᵥ (U *ᵥ y)
  have hX : 0 < X ⬝ᵥ X := N_pos c x hc hx
  have hY : 0 < Y ⬝ᵥ Y := N_pos c y hc hy
  have hv : 0 < v ⬝ᵥ v := N_pos e (U *ᵥ x) he ((map_dot hU x x).trans hx)
  have hw : 0 < w ⬝ᵥ w := N_pos e (U *ᵥ y) he ((map_dot hU y y).trans hy)
  have hV : 0 < (W *ᵥ v) ⬝ᵥ (W *ᵥ v) := by rw [map_dot hW]; exact hv
  have hW' : 0 < (W *ᵥ w) ⬝ᵥ (W *ᵥ w) := by rw [map_dot hW]; exact hw
  refine ⟨mul_pos hX hv, mul_pos hY hw, div_nonneg (sq_nonneg _) (mul_pos hv hw).le,
      (div_le_one (mul_pos hv hw)).mpr (dot_sq_bound v w), ?_, ?_, ?_⟩
  · have h := dot_sq_bound X (W *ᵥ v)
    rw [map_dot hW] at h
    exact h
  · have h := dot_sq_bound Y (W *ᵥ w)
    rw [map_dot hW] at h
    exact h
  · intro d g z hd hg hdz hgz
    have hh := angle_bound X Y (W *ᵥ v) (W *ᵥ w) hX hY hV hW' hcx d g z hd hg hdz hgz
    simp only [map_dot hW] at hh
    exact hh

end
end ATG.PTest
