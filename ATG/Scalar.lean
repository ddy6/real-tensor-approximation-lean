import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Scalar inequalities used in the dimension-independent estimate. -/

namespace ATG
noncomputable section

def cost (b t : ℝ) := t^2 / (b + t^2)
def reward (b t : ℝ) := 2*b*t / (b + t^2)

/-- The inputs r and s are the norms of the complementary and ordinary
projections. The unit-circle relations also cover zero projections. -/
theorem direction {b t w z r s x : ℝ} (hb : 0 < b) (ht : 0 ≤ t)
    (hrs : r^2 + s^2 = 1) (hwz : w^2 + z^2 = 1)
    (hx : x ≤ r^2*w + r*s*z) :
    2*t*x - r^2*t^2 - b*s^2 ≤ w * reward b t - (b-1) * cost b t := by
  let g := 2*t*(r^2*w+r*s*z) - r^2*t^2 - b*s^2
  have hdet :
      (b+t^2)*g + (g-t*w)^2 - 2*b*t*w + (b-1)*t^2 =
        -((2*t*w-t^2+b)*r*s + t*z*(s^2-r^2))^2 := by
    let a := 2*t*w - t^2
    have aux : g^2 + ((a+b)*r*s + t*z*(s^2-r^2))^2 =
        (r^2+s^2) * ((a*r + t*z*s)^2 + (t*z*r-b*s)^2) := by
      dsimp [g,a]
      ring
    rw [hrs, one_mul] at aux
    dsimp [a,g] at aux
    dsimp [g]
    linear_combination aux + (t^2*z^2 + b*(2*t*w-t^2)) * hrs + t^2 * hwz
  have hg : (b+t^2)*g ≤ 2*b*t*w - (b-1)*t^2 := by
    nlinarith only [hdet, sq_nonneg (g-t*w),
      sq_nonneg ((2*t*w-t^2+b)*r*s + t*z*(s^2-r^2))]
  refine le_trans (b := g) ?_ ?_
  · dsimp [g]
    linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*t by positivity)]
  · unfold reward cost
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, le_div_iff₀ (by positivity)]
    linarith only [hg]

/-- The product relation holds for the four corners of any rank-one array.
The two cost terms use the opposite corners from the rewards. -/
theorem rectangle {b x y u v : ℝ} (hb : 0 < b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hxy : x*y = u*v) :
    reward b x * reward b y ≤ 2*b * (cost b u + cost b v) := by
  have hd : (b+u*v)^2 ≤ (b+x^2)*(b+y^2) := by
    rw [← hxy]
    nlinarith only [mul_nonneg hb.le (sq_nonneg (x-y))]
  have hmid : 2*b*(u*v)/(b+u*v)^2 ≤ cost b u + cost b v := by
    unfold cost
    rw [div_add_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
    have hid :
        (u^2*(b+v^2) + (b+u^2)*v^2)*(b+u*v)^2 -
            2*b*(u*v)*((b+u^2)*(b+v^2)) =
        b^3*(u-v)^2 + 2*b^2*u^2*v^2 + b*u^2*v^2*(u^2+v^2) +
          2*b*u^3*v^3 + 2*u^4*v^4 := by ring
    apply sub_nonneg.mp
    rw [hid]
    positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left hmid (by positivity : 0 ≤ 2*b))
  unfold reward
  rw [div_mul_div_comm, ← mul_div_assoc]
  have heq : 2*b*x*(2*b*y) = 2*b*(2*b*(u*v)) := by rw [← hxy]; ring
  rw [heq]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hd

end
end ATG
