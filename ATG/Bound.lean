import ATG.Grid

/-! An explicit upper bound for normalized singular-coordinate data. -/
namespace ATG
open Finset
noncomputable section

/-- Eliminate an auxiliary nonnegative cost by completing the square. -/
theorem budget {m G H : ℝ} (hm : 0 < m)
    (hG : G^2 ≤ 4*(1+1/Real.sqrt m)*H) :
    (2+1/Real.sqrt m)*m + G - (1/Real.sqrt m)*H ≤ 2*m + 2*Real.sqrt m + 1 := by
  have hr : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have he : 0 < 1/Real.sqrt m := by positivity
  have hs : (1/Real.sqrt m)*m = Real.sqrt m := by
    rw [one_div, inv_mul_eq_iff_eq_mul₀ hr.ne']
    exact (Real.mul_self_sqrt hm.le).symm
  have h : (1/Real.sqrt m)*G - (1/Real.sqrt m)^2*H ≤ 1+1/Real.sqrt m := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*(1+1/Real.sqrt m) by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left hG (sq_nonneg (1/Real.sqrt m)),
      sq_nonneg ((1/Real.sqrt m)*G - 2*(1+1/Real.sqrt m))]
  have h' : G - (1/Real.sqrt m)*H ≤ Real.sqrt m + 1 := by
    apply le_of_mul_le_mul_left _ he
    linarith only [h, one_div_mul_cancel hr.ne']
  linarith only [hs,h']

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The log-free bound in singular coordinates. Here t is the array of
singular values, w the absolute diagonal overlaps, z their perpendicular
lengths, r and s the projection lengths, and x the projected inner products.
The passage from arbitrary matrices to these hypotheses is in the note. -/
theorem projected_bound {m : ℝ} (hm : 0 < m)
    {w t z r s x : ι × κ → ℝ} (hw : Weights w) (ht : ∀ a, 0 ≤ t a)
    (hp : ∀ a b, t a * t b = t (a.1,b.2) * t (b.1,a.2))
    (hrs : ∀ a, (r a)^2 + (s a)^2 = 1)
    (hwz : ∀ a, (w a)^2 + (z a)^2 = 1)
    (hx : ∀ a, x a ≤ (r a)^2 * w a + r a * s a * z a)
    (hs : ∑ a, (s a)^2 = m) :
    m + ∑ a, (2*t a*x a - (r a)^2*(t a)^2) ≤ 2*m + 2*Real.sqrt m + 1 := by
  let b := 1 + 1/Real.sqrt m
  have hb : 0 < b := by unfold b; positivity
  have hsum := sum_le_sum (s := univ)
    (fun a _ => direction hb (ht a) (hrs a) (hwz a) (hx a))
  rw [sum_sub_distrib, ← mul_sum, hs, sum_sub_distrib (f := fun a => w a * reward b (t a)),
    ← mul_sum] at hsum
  have hg := budget hm (grid hw ht hp hb)
  change (2+1/Real.sqrt m)*m + (∑ a, w a * reward b (t a)) -
    (1/Real.sqrt m)*(∑ a, cost b (t a)) ≤ _ at hg
  dsimp [b] at hsum hg
  linarith only [hsum,hg]

end
end ATG
