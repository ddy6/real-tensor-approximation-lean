import ATG.AngleScalar

/-! A division-free chord inequality between two rational endpoints. -/
namespace ATG.Angle
noncomputable section

variable {a k t l u : ℝ}

theorem bpos (ha : 0 < a) (ha' : a < 1) : 0 < b a := by
  unfold b
  nlinarith

theorem den_mono (ha : 0 < b a) (hl : 0 ≤ l) (ht : l ≤ t) :
    den a k l ≤ den a k t := by
  unfold den
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl ht 2) ha.le,
    mul_le_mul_of_nonneg_left ht (sq_nonneg k)]

theorem good_between (gl : good a k l) (gu : good a k u) (hl : 0 ≤ l)
    (hlt : l ≤ t) (htu : t ≤ u) : good a k t :=
  ⟨gl.1,gl.2.1,(mul_le_mul_of_nonneg_left htu gl.1.le).trans gu.2.2.1,
    gl.2.2.2.trans_le (den_mono (bpos gl.1 gl.2.1) hl hlt)⟩

theorem inverse_chord (gl : good a k l) (hl : 0 ≤ l)
    (hlt : l ≤ t) (htu : t ≤ u) :
    (u-l)*(1/den a k t) ≤ (u-t)*(1/den a k l)+(t-l)*(1/den a k u) := by
  have hb := bpos gl.1 gl.2.1
  have ht := hl.trans hlt
  have hu := ht.trans htu
  have dl := gl.2.2.2
  have dt := dl.trans_le (den_mono hb hl hlt)
  have du := dt.trans_le (den_mono hb ht htu)
  have hh : 0 ≤ (b a*(t+l)+k^2)*den a k u - (b a*(u+t)+k^2)*den a k l := by
    have he : (b a*(t+l)+k^2)*den a k u - (b a*(u+t)+k^2)*den a k l =
        (u-l)*(b a^2*(t*(u+l)+l*u) + b a*k^2*(1+l+t+u) + k^4) := by
      unfold den
      ring
    rw [he]
    exact mul_nonneg (sub_nonneg.mpr (hlt.trans htu)) (by positivity)
  field_simp
  have hz := mul_nonneg (mul_nonneg (sub_nonneg.mpr htu) (sub_nonneg.mpr hlt)) hh
  unfold den at hz ⊢
  linarith only [hz]


private theorem affine_product (hlt : l ≤ t) (htu : t ≤ u)
    {X Y Z : ℝ} (hx : (u-l)*Y ≤ (u-t)*X+(t-l)*Z) (hxz : Z ≤ X)
    {m d : ℝ} (hd : 0 ≤ d) (hm : 0 ≤ m-d*t) :
    (u-l)*((m-d*t)*Y) ≤ (u-t)*((m-d*l)*X)+(t-l)*((m-d*u)*Z) := by
  linarith only [mul_le_mul_of_nonneg_left hx hm,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr htu) (sub_nonneg.mpr hlt))
      (mul_nonneg hd (sub_nonneg.mpr hxz))]

theorem cost_chord (gl : good a k l) (gu : good a k u)
    (hl : 0 ≤ l) (hu : u ≤ 1) (hlt : l ≤ t) (htu : t ≤ u) :
    (u-l)*cost a k t ≤ (u-t)*cost a k l + (t-l)*cost a k u := by
  have h0 := inverse_chord gl hl hlt htu
  have hu' := sub_nonneg.mpr hu
  have h1 := one_div_le_one_div_of_le gl.2.2.2
    (den_mono (k := k) (bpos gl.1 gl.2.1) hl (hlt.trans htu))
  have h2 := affine_product hlt htu h0 h1 (m := 1) (d := 1)
    (by norm_num) (by linarith)
  simp only [one_mul] at h2
  have h3 := mul_le_mul (sub_le_sub_left (hlt.trans htu) 1) h1
    (one_div_nonneg.mpr gu.2.2.2.le) (sub_nonneg.mpr ((hlt.trans htu).trans hu))
  have ht := good_between gl gu hl hlt htu
  have h4 := affine_product hlt htu h2 h3 gl.1.le (sub_nonneg.mpr ht.2.2.1)
  have h5 := mul_le_mul (sub_le_sub_left (mul_le_mul_of_nonneg_left (hlt.trans htu) gl.1.le) k)
    h3 (mul_nonneg hu' (one_div_nonneg.mpr gu.2.2.2.le)) (sub_nonneg.mpr gl.2.2.1)
  have h6 := affine_product hlt htu h4 h5 gl.1.le (sub_nonneg.mpr ht.2.2.1)
  unfold cost
  simp only [div_eq_mul_inv] at h6 ⊢
  linarith only [h6]

theorem test_chord (gl : good a k l) (gu : good a k u)
    (hl : 0 ≤ l) (hu : u ≤ 1) (hlt : l ≤ t) (htu : t ≤ u)
    {w : ℝ} (hw : 0 ≤ w) :
    (u-t)*test a k l w + (t-l)*test a k u w ≤ (u-l)*test a k t w := by
  unfold test base
  linarith only [mul_le_mul_of_nonneg_right (cost_chord gl gu hl hu hlt htu) hw]

theorem pair_chord {a' k' X Y : ℝ} (hl : 0 ≤ l) (hu : u ≤ 1)
    (hlu : l < u) (hlt : l ≤ t) (htu : t ≤ u) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (gl : good a k l) (gu : good a k u) (gl' : good a' k' (1-l)) (gu' : good a' k' (1-u))
    (h₁ : target ≤ test a k l X + test a' k' (1-l) Y)
    (h₂ : target ≤ test a k u X + test a' k' (1-u) Y) :
    target ≤ test a k t X + test a' k' (1-t) Y := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlu)
  have h3 := test_chord gu' gl' (by linarith) (by linarith)
    (sub_le_sub_left htu 1) (sub_le_sub_left hlt 1) hy
  linarith only [h3, test_chord gl gu hl hu hlt htu hx,
    mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr htu),
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hlt)]

end
end ATG.Angle
