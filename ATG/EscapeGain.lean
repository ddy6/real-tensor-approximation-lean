import ATG.SmallCoordinates
import ATG.Supremum

/-! Columnwise gain control at large singular products. -/
namespace ATG.Escape
open Matrix Finset SmallCoordinates LogFree
noncomputable section

def g (f : Frame Grid) (a : Grid) :=
  2*f.t a*(f.Q*f.V) a a - f.Q a a * (f.t a)^2

def bare (f : Frame Grid) (a : Grid) :=
  2*f.t a*f.V a a - (f.t a)^2

theorem gain_eq (f : Frame Grid) :
    2*trace f.P + 2*trace f.N - energy f.Δ = trace f.P + ∑ a, g f a := by
  have he : energy (f.Q*f.Y) = ∑ a, f.Q a a * (f.t a)^2 := by
    rw [energy_projection f.Qt f.QQ, f.Yt, trace]
    apply sum_congr rfl
    intro a _
    rw [diag_apply, Frame.Y, Matrix.mul_diagonal, diagonal_mul]
    ring
  have ht : trace ((f.Q*f.V)ᵀ*(f.Q*f.Y)) = ∑ a, f.t a*(f.Q*f.V) a a := by
    rw [transpose_mul, f.Qt, Matrix.mul_assoc f.Vᵀ, ← Matrix.mul_assoc f.Q, f.QQ,
      ← Matrix.mul_assoc, ← f.Qt, ← transpose_mul, f.Qt, trace]
    apply sum_congr rfl
    intro a _
    rw [diag_apply, Frame.Y, Matrix.mul_diagonal, transpose_apply, mul_comm]
  rw [← f.square, Matrix.mul_sub, energy_sub, energy_right f.tv, f.energy_Q, f.trace_Q,
    he, ht]
  unfold g
  simp only [mul_assoc (2:ℝ), sum_sub_distrib, ← mul_sum]
  ring

theorem proj_nonneg (P : Big) (hp : Pᵀ = P) (hpp : P*P = P) (a : Grid) :
    0 ≤ P a a := by
  have h : (∑ i, (P a i)^2) = P a a := by
    simpa only [Matrix.mul_apply, transpose_apply, sq] using
      congrArg (fun B : Big => B a a) (show P*Pᵀ = P by rw [hp,hpp])
  rw [← h]
  exact sum_nonneg fun i _ => sq_nonneg _

theorem proj_entry (f : Frame Grid) (P : Big) (hp : Pᵀ = P) (hpp : P*P = P)
    (a : Grid) : ((P*f.V) a a)^2 ≤ P a a := by
  have h : (∑ i, (P a i)^2) = P a a := by
    simpa only [Matrix.mul_apply, transpose_apply, sq] using
      congrArg (fun B : Big => B a a) (show P*Pᵀ = P by rw [hp,hpp])
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun i => P a i) (fun i => f.V i a)
  rw [h, col_sq f.vt, mul_one] at hc
  exact hc

theorem gain_le (f : Frame Grid) (a : Grid) : g f a ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right (proj_entry f f.Q f.Qt f.QQ a) (sq_nonneg (f.t a))
  unfold g
  linarith only [h, sq_nonneg (f.t a * (f.Q*f.V) a a - 1)]

theorem product_bound (f : Frame Grid) (hg : 4 ≤ ∑ a, g f a) (a : Grid) :
    f.Q a a * (f.t a)^2 ≤ 12 := by
  have hl : ∑ b ∈ univ.erase a, g f b ≤ 8 := by
    refine le_trans (sum_le_sum fun b _ => gain_le f b) ?_
    rw [sum_const, card_erase_of_mem (mem_univ a), card_univ]
    norm_num [Grid,I]
  rw [← sum_erase_add _ _ (mem_univ a)] at hg
  have hb : -4 ≤ g f a := by linarith
  unfold g at hb
  have h := mul_le_mul_of_nonneg_right (proj_entry f f.Q f.Qt f.QQ a) (sq_nonneg (f.t a))
  linarith only [h, hb, sq_nonneg (f.t a * (f.Q*f.V) a a - 2)]

theorem large_column (f : Frame Grid) (hg : 4 ≤ ∑ a, g f a) (a : Grid)
    {d : ℝ} (ha : 1 ≤ d*f.t a) :
    1-12*d^2 ≤ f.P a a := by
  have hh := pow_le_pow_left₀ zero_le_one ha 2
  have h := mul_le_mul_of_nonneg_left hh (proj_nonneg f.Q f.Qt f.QQ a)
  have he : f.Q a a = 1-f.P a a := by rw [Frame.Q, sub_apply, one_apply_eq]
  linarith only [h, he, mul_le_mul_of_nonneg_left (product_bound f hg a) (sq_nonneg d)]

theorem light_column (f : Frame Grid) (hf : trace f.P = 2)
    (hg : 4 ≤ ∑ a, g f a) {a b : Grid} (hab : a ≠ b)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/100) (ha : 1 ≤ d*f.t a) (hb : 1 ≤ d*f.t b)
    (x : Grid) (hxa : x ≠ a) (hxb : x ≠ b) :
    g f x ≤ bare f x + 100*d := by
  have hsum : (∑ y ∈ ({a,b,x} : Finset Grid), f.P y y) ≤ ∑ y, f.P y y :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => proj_nonneg f.P f.pt f.pp y)
  rw [sum_insert (by simp [hab,Ne.symm hxa]), sum_insert (by simp [Ne.symm hxb]),
    sum_singleton] at hsum
  change ∑ y, f.P y y = 2 at hf
  have hp : f.P x x ≤ 24*d^2 := by
    linarith only [hsum, hf, large_column f hg a ha, large_column f hg b hb]
  have hq : f.Q x x = 1-f.P x x := by rw [Frame.Q, sub_apply, one_apply_eq]
  have hq' : 1/2 ≤ f.Q x x := by
    linarith only [hp,hq,pow_le_pow_left₀ hd.le hd' 2]
  have ht : f.t x ≤ 5 := by
    nlinarith only [product_bound f hg x,
      mul_le_mul_of_nonneg_right hq' (sq_nonneg (f.t x)), sq_nonneg (f.t x - 5)]
  have hv : -5*d ≤ (f.P*f.V) x x := by
    nlinarith only [proj_entry f f.P f.pt f.pp x, hp, hd, sq_nonneg d]
  have h₁ := mul_le_mul_of_nonneg_left hv (f.pos x)
  have h₂ := mul_le_mul_of_nonneg_right ht hd.le
  have h₃ := mul_le_mul_of_nonneg_right hp (sq_nonneg (f.t x))
  have h₄ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (f.pos x) ht 2) (sq_nonneg d)
  have h₅ := mul_le_mul_of_nonneg_left hd' hd.le
  unfold g bare
  rw [hq, Frame.Q, Matrix.sub_mul, Matrix.one_mul, sub_apply]
  linarith only [h₁,h₂,h₃,h₄,h₅,hd]

end
end ATG.Escape
