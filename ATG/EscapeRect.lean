import ATG.EscapeGain

/-! A rectangle of unprojected singular products has improvement at most one.
Two dominant products can be removed leaving two such rectangles. -/
namespace ATG.Escape
open Matrix Finset SmallCoordinates LogFree
noncomputable section

structure Factors (f : Frame Grid) where
  c : I → ℝ
  e : I → ℝ
  U : Mat
  W : Mat
  ht : ∀ a, f.t a = c a.1 * e a.2
  hv : f.V = cross W U
  hU : Uᵀ * U = 1
  hW : Wᵀ * W = 1

variable {f : Frame Grid} (z : Factors f)

private theorem group_sq (c : I → ℝ) (W : Mat) (hw : Wᵀ * W = 1)
    (s t : Finset I) :
    (∑ i ∈ s, ∑ j ∈ t, (c i * W i j)^2) ≤ ∑ i ∈ s, (c i)^2 := by
  apply sum_le_sum
  intro i _
  simp only [mul_pow, ← mul_sum]
  refine mul_le_of_le_one_right (sq_nonneg _) ?_
  rw [← row_sq (Matrix.mul_eq_one_comm.mp hw) i]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

include z in
theorem bare_rectangle (s t : Finset I) : ∑ a ∈ s ×ˢ t, bare f a ≤ 1 := by
  let l (a : Grid) := z.c a.1 * z.W a.1 a.2
  let r (a : Grid) := z.e a.2 * z.U a.2 a.1
  let D := s ×ˢ t
  have hl : ∑ a ∈ D, (l a)^2 ≤ ∑ i ∈ s, (z.c i)^2 := by
    rw [show D = s ×ˢ t by rfl, sum_product]
    exact group_sq _ _ z.hW _ _
  have hr : ∑ a ∈ D, (r a)^2 ≤ ∑ j ∈ t, (z.e j)^2 := by
    rw [show D = s ×ˢ t by rfl, sum_product, sum_comm]
    exact group_sq _ _ z.hU _ _
  have he : ∑ a ∈ D, (f.t a)^2 = (∑ i ∈ s, (z.c i)^2)*(∑ j ∈ t, (z.e j)^2) := by
    rw [show D = s ×ˢ t by rfl, sum_product, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    simp only [z.ht, mul_pow]
  have hb : (∑ a ∈ D, l a * r a)^2 ≤ ∑ a ∈ D, (f.t a)^2 := by
    rw [he]
    exact (sum_mul_sq_le_sq_mul_sq D l r).trans
      (mul_le_mul hl hr (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
  have heq (a : Grid) : bare f a = 2*(l a * r a) - (f.t a)^2 := by
    simp only [bare, z.ht, z.hv, cross, of_apply, l, r]; ring
  simp_rw [heq]
  rw [sum_sub_distrib, ← mul_sum]
  change 2 * (∑ a ∈ D, l a * r a) - (∑ a ∈ D, (f.t a)^2) ≤ 1
  linarith only [hb,sq_nonneg ((∑ a ∈ D, l a * r a)-1)]

theorem two_regions (hf : trace f.P = 2) (hg : 4 ≤ ∑ a, g f a)
    {a b : Grid} (hab : a ≠ b) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/100)
    (ha : 1 ≤ d*f.t a) (hb : 1 ≤ d*f.t b)
    (S T : Finset Grid) (hS : ∑ x ∈ S, bare f x ≤ 1) (hT : ∑ x ∈ T, bare f x ≤ 1)
    (hST : Disjoint S T)
    (hcover : ∀ x : Grid, x ∈ S ∪ T ↔ x ≠ a ∧ x ≠ b) :
    ∑ x, g f x ≤ 4+900*d := by
  have h : ∀ x : Grid, g f x ≤ (if x = a then 1 else 0) + (if x = b then 1 else 0) +
      (if x ∈ S ∪ T then bare f x else 0) + 100*d := by
    intro x
    by_cases hxa : x = a
    · subst x; simp only [hcover, hab, Ne, not_true_eq_false, false_and, if_true,
        if_false, not_false_eq_true]
      linarith only [gain_le f a, hd]
    by_cases hxb : x = b
    · subst x; simp only [hcover, Ne.symm hab, Ne, not_true_eq_false, and_false,
        if_true, if_false, not_false_eq_true]
      linarith only [gain_le f b, hd]
    simpa [hxa,hxb,hcover] using light_column f hf hg hab hd hd' ha hb x hxa hxb
  refine le_trans (sum_le_sum (fun x _ => h x)) ?_
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_ite_mem, univ_inter,
    sum_union hST, sum_const, card_univ]
  simp only [sum_ite_eq', mem_univ, if_true, nsmul_eq_mul, Fintype.card_prod,
    Fintype.card_fin, I, Grid]
  norm_num
  linarith only [hS,hT]

include z in
theorem two_large (hf : trace f.P = 2) (hg : 4 ≤ ∑ a, g f a)
    {a b : Grid} (hab : a ≠ b) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/100)
    (ha : 1 ≤ d*f.t a) (hb : 1 ≤ d*f.t b)
    (halign : a.1 = b.1 ∨ a.2 = b.2) :
    ∑ x, g f x ≤ 4+900*d := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  change i = k ∨ j = l at halign
  rcases halign with h|h
  · subst k
    apply two_regions hf hg hab hd hd' ha hb _ _
      (bare_rectangle z (univ.erase i) univ)
      (bare_rectangle z {i} ((univ.erase j).erase l))
    · apply disjoint_left.mpr
      rintro ⟨p,q⟩
      simp
      tauto
    · rintro ⟨p,q⟩
      simp
      tauto
  · subst l
    apply two_regions hf hg hab hd hd' ha hb _ _
      (bare_rectangle z univ (univ.erase j))
      (bare_rectangle z ((univ.erase i).erase k) {j})
    · apply disjoint_left.mpr
      rintro ⟨p,q⟩
      simp
      tauto
    · rintro ⟨p,q⟩
      simp
      tauto

end
end ATG.Escape
