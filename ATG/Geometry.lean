import ATG.Bound
import Mathlib.Analysis.InnerProductSpace.Basic

/-! From real singular vector data and a complementary projection to the bound. -/
namespace ATG
open Finset
open scoped InnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem overlap {u v q : V} (hu : ‖u‖ = 1)
    (hq : ⟪q,u⟫_ℝ = ‖q‖^2) :
    ⟪q,v⟫_ℝ ≤ ‖q‖^2 * |⟪u,v⟫_ℝ| +
      ‖q‖ * ‖q - u‖ * ‖v - ⟪u,v⟫_ℝ • u‖ := by
  have hn : ‖q - ‖q‖^2 • u‖ = ‖q‖ * ‖q - u‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, norm_sub_sq_real, norm_sub_sq_real q u, real_inner_smul_right,
      hq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hu]
    ring
  have hc := real_inner_le_norm (q - ‖q‖^2 • u) (v - ⟪u,v⟫_ℝ • u)
  rw [hn, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, hq] at hc
  linarith only [hc, mul_le_mul_of_nonneg_left (le_abs_self ⟪u,v⟫_ℝ) (sq_nonneg ‖q‖)]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem weights_of_products {w A B : ι × κ → ℝ}
    (hw : ∀ a, w a = |A a * B a|)
    (hr : ∀ i, ∑ j, (A (i,j))^2 = 1) (hr' : ∀ i, ∑ j, (B (i,j))^2 = 1)
    (hc : ∀ j, ∑ i, (A (i,j))^2 = 1) (hc' : ∀ j, ∑ i, (B (i,j))^2 = 1) :
    Weights w := by
  have hp (a) : w a ≤ (A a)^2/2 + (B a)^2/2 := by
    rw [hw, abs_le]
    constructor <;> nlinarith only [sq_nonneg (A a - B a), sq_nonneg (A a + B a)]
  constructor
  · intro a; rw [hw]; exact abs_nonneg _
  · intro i
    refine le_trans (sum_le_sum (fun j _ => hp (i,j))) ?_
    rw [sum_add_distrib, ← sum_div, ← sum_div, hr, hr']
    norm_num
  · intro j
    refine le_trans (sum_le_sum (fun i _ => hp (i,j))) ?_
    rw [sum_add_distrib, ← sum_div, ← sum_div, hc, hc']
    norm_num

/-- The vectors x are the ordinary outputs on the right singular vectors v.
The two energy equalities are trace identities for the complementary
projection Q in the left and right singular bases respectively. -/
theorem singular_bound {m : ℝ} (hm : 0 < m)
    (Q : V →ₗ[ℝ] V) (hcontract : ∀ y, ‖Q y‖ ≤ ‖y‖)
    (horth : ∀ y z, ⟪Q y,Q z⟫_ℝ = ⟪Q y,z⟫_ℝ)
    (u v x : ι × κ → V) (hu : ∀ a, ‖u a‖ = 1) (hv : ∀ a, ‖v a‖ = 1)
    (hx : ∀ a, Q (x a) = 0)
    (hleft : ∑ a, ‖Q (u a) - u a‖^2 = m)
    (hright : ∑ a, (1 - ‖Q (v a)‖^2) = m)
    (hw : Weights (fun a => |⟪u a,v a⟫_ℝ|))
    (c : ι → ℝ) (e : κ → ℝ) (hc : ∀ i, 0 ≤ c i) (he : ∀ j, 0 ≤ e j) :
    ∑ a, (1 - ‖v a - (x a + (c a.1*e a.2) • u a)‖^2) ≤
      2*m + 2*Real.sqrt m + 1 := by
  let t (a : ι × κ) := c a.1*e a.2
  have huq (a) : ⟪Q (u a),u a⟫_ℝ = ‖Q (u a)‖^2 := by
    rw [← horth, real_inner_self_eq_norm_sq]
  have hrs (a) : ‖Q (u a)‖^2 + ‖Q (u a) - u a‖^2 = 1 := by
    rw [norm_sub_sq_real, huq, hu]; ring
  have hwz (a) : |⟪u a,v a⟫_ℝ|^2 + ‖v a - ⟪u a,v a⟫_ℝ • u a‖^2 = 1 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (v a) (u a),
        norm_smul, Real.norm_eq_abs, hu, hv, mul_one, sq_abs]; ring
  have hp (a b : ι × κ) : t a*t b = t (a.1,b.2)*t (b.1,a.2) := by unfold t; ring
  refine le_trans ?_ (projected_bound hm hw (t := t) (fun a => mul_nonneg (hc _) (he _))
    hp hrs hwz (fun a => overlap (hu a) (huq a)) hleft)
  conv_rhs => lhs; rw [← hright]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro a _
  have hl := pow_le_pow_left₀ (norm_nonneg _) (hcontract (v a - (x a + t a • u a))) 2
  rw [map_sub, map_add, hx, zero_add, map_smul, norm_sub_sq_real (Q (v a)),
    real_inner_smul_right, real_inner_comm (Q (u a)) (Q (v a)), horth,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hl
  dsimp [t] at hl ⊢
  linarith only [hl]

end
end ATG
