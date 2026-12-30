import ATG.Chord

/-! A local certificate suffices for the whole closed interval. -/
namespace ATG.Angle
noncomputable section

def cut (a c : ℝ) := b a*b c/(a+c-a*c)^2

def low (a c k l r : ℝ) : Prop :=
  good a k r ∧ good c l (1-r) ∧
    target ≤ base a k r + base c l (1-r) - cost a k r - cost c l (1-r)

def high (a k l r θ : ℝ) : Prop :=
  let z := base a k r + base a l (1-r) - target
  let d := cost a k r
  let e := cost a l (1-r)
  good a k r ∧ good a l (1-r) ∧ d ≤ z ∧ e ≤ z ∧ d*e*(1-θ) ≤ (z-d)*(z-e)

variable {r p q x y ρ δ L : ℝ}

theorem cost_nonneg {a k t : ℝ} (g : good a k t) (ht : t ≤ 1) :
    0 ≤ cost a k t := div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ht)) g.2.2.2.le

theorem low_value (h : Data r p q x y ρ δ L) {a c k l t : ℝ}
    (hl : 0 ≤ t) (hu : t ≤ 1) (hc : low a c k l t) :
    target ≤ test a k t (x^2/p) + test c l (1-t) (y^2/q) := by
  have hx := (div_le_one h.pos).mpr h.xx
  have hy := (div_le_one h.pos').mpr h.yy
  unfold test
  linarith only [hc.2.2, mul_le_of_le_one_right (cost_nonneg hc.1 hu) hx,
    mul_le_of_le_one_right (cost_nonneg hc.2.1 (by linarith)) hy]

theorem high_value (h : Data r p q x y ρ δ L) {a k l t θ : ℝ}
    (hl : 0 ≤ t) (hu : t ≤ 1) (hc : high a k l t θ) (hθ : θ ≤ ρ) :
    target ≤ test a k t (x^2/p) + test a l (1-t) (y^2/q) := by
  have hd := cost_nonneg hc.1 hu
  have he := cost_nonneg hc.2.1 (by linarith)
  have hz := h.joint _ _ _ hd he hc.2.2.1 hc.2.2.2.1
    ((mul_le_mul_of_nonneg_left (sub_le_sub_left hθ 1) (mul_nonneg hd he)).trans hc.2.2.2.2)
  unfold test
  linarith only [hz]

def box (l u a c k j z m n : ℝ) : Prop :=
  0 ≤ l ∧ l < u ∧ u ≤ 1 ∧ low a c k j l ∧ low a c k j u ∧
    high z m n l (cut a c) ∧ high z m n u (cut a c)

theorem box_value (h : Data r p q x y ρ δ L) {l u a c k j z m n : ℝ}
    (hb : box l u a c k j z m n) (hl : l ≤ r) (hu : r ≤ u) :
    target ≤ δ + L := by
  obtain ⟨hl0,hlu,hu1,g,g',w,w'⟩ := hb
  have hx := div_nonneg (sq_nonneg x) h.pos.le
  have hy := div_nonneg (sq_nonneg y) h.pos'.le
  have hsu : 0 ≤ 1-u := by linarith
  rcases le_total ρ (cut a c) with hr|hr
  · have hg : 0 < a+c-a*c := by
      linarith only [g.1.1,mul_pos g.2.1.1 (sub_pos.mpr g.1.2.1)]
    have hang := (le_div_iff₀ (sq_pos_of_pos hg)).mp hr
    have hl' := good_between g.1 g'.1 hl0 hl hu
    have hu' := good_between g'.2.1 g.2.1 hsu (sub_le_sub_left hu 1) (sub_le_sub_left hl 1)
    apply le_trans _ (combine h hl' hu' hang)
    exact pair_chord hl0 hu1 hlu hl hu hx hy g.1 g'.1 g.2.1 g'.2.1
      (low_value h hl0 (hlu.le.trans hu1) g) (low_value h (hl0.trans hlu.le) hu1 g')
  · have hl' := good_between w.1 w'.1 hl0 hl hu
    have hu' := good_between w'.2.1 w.2.1 hsu (sub_le_sub_left hu 1) (sub_le_sub_left hl 1)
    apply le_trans _ (combine h hl' hu' (common h z))
    exact pair_chord hl0 hu1 hlu hl hu hx hy w.1 w'.1 w.2.1 w'.2.1
      (high_value h hl0 (hlu.le.trans hu1) w hr) (high_value h (hl0.trans hlu.le) hu1 w' hr)
end
end ATG.Angle
