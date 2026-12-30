import ATG.Frame
import Mathlib.Tactic.Abel

/-! The second Frobenius norm estimate for the sharp coefficient bound. -/

namespace ATG.Frame
open Matrix Finset
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Frame ι)

private theorem k_le_u (i : ι) : f.k i ≤ f.u i := by
  have hu := div_nonneg (f.pos i) (f.epos i).le
  change 0 ≤ f.u i at hu
  have hs : f.k i ^ 2 ≤ f.u i ^ 2 := by
    rw [f.ksq, f.usq]
    linarith only [sq_nonneg (f.h i)]
  nlinarith only [hs, hu]

/-- The diagonal weights control the mismatch between left and right
multiplication. No division by a singular value is required. -/
theorem gamma_sq (i j : ι) :
    ((1 - f.h i - f.h j)*(f.u i - f.u j))^2 ≤ (f.k i - f.k j)^2 := by
  have hk := add_le_add (f.k_le_u i) (f.k_le_u j)
  have hk0 := add_nonneg (f.kpos i) (f.kpos j)
  have hu0 : 0 ≤ f.u i := (f.kpos i).trans (f.k_le_u i)
  have hu1 : 0 ≤ f.u j := (f.kpos j).trans (f.k_le_u j)
  rcases (add_nonneg hu0 hu1).eq_or_lt with hz|hz
  · have hi : f.u i = 0 := by linarith
    have hj : f.u j = 0 := by linarith
    rw [hi, hj, sub_zero, mul_zero]
    simpa only [sq, zero_mul] using sq_nonneg (f.k i - f.k j)
  have heq : (1-f.h i-f.h j)*(f.u i-f.u j)*(f.u i+f.u j) =
      (f.k i-f.k j)*(f.k i+f.k j) := by
    rw [mul_assoc, mul_comm (f.u i - f.u j), mul_comm (f.k i - f.k j),
      ← sq_sub_sq, ← sq_sub_sq, f.usq, f.usq, f.ksq, f.ksq]
    ring
  apply le_of_mul_le_mul_right _ (pow_pos hz 2)
  rw [← mul_pow, heq, mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk0 hk 2) (sq_nonneg _)

omit [DecidableEq ι] in
private theorem entry_trace (X Y : Matrix ι ι ℝ) :
    trace (Xᵀ * Y) = ∑ i, ∑ j, X i j * Y i j := by
  simp only [trace, diag_apply, mul_apply, transpose_apply]
  exact sum_comm

private theorem commute_trace :
    trace (f.Nᵀ * f.Nᵀ) ≤ trace (f.Nᵀ * (f.K * f.V)) := by
  let g := fun i j => f.V i j * f.k j * (f.k i * f.V i j)
  have hs : ∑ i, ∑ j, g j i = ∑ i, ∑ j, g i j := sum_comm
  have he : ∑ i, ∑ j, (g i j + g j i) = 2 * ∑ i, ∑ j, g i j := by
    simp only [sum_add_distrib]; rw [hs, two_mul]
  rw [entry_trace, entry_trace]
  simp only [transpose_apply, N, K, mul_diagonal, diagonal_mul]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  change 2 * _ ≤ 2 * ∑ i, ∑ j, g i j
  rw [← he, mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  dsimp [g]
  linarith only [mul_nonneg (mul_nonneg (f.kpos i) (f.kpos j))
    (sq_nonneg (f.V i j - f.V j i))]

/-- The energy of the commutator is bounded by that of the skew part
of N, which in turn is controlled by the projection defect D. -/
theorem commute_energy :
    energy (f.N - f.K * f.V) ≤ 4 * energy f.D := by
  have hN : energy f.N = energy f.K := energy_left f.vt f.K
  have hD : f.N - f.Nᵀ = f.D + (-f.Dᵀ) := by
    rw [D, transpose_add, transpose_sub, f.pt, H, diagonal_transpose]
    abel
  calc
    _ ≤ energy (f.N - f.Nᵀ) := by
      rw [energy_sub, energy_sub, energy_transpose f.N, energy_right f.tv]
      linarith only [hN, f.commute_trace]
    _ ≤ 4 * energy f.D := by
      rw [hD]
      refine le_trans (energy_add_le _ _) ?_
      rw [energy_neg, energy_transpose]; linarith

private theorem bv_entry (i j : ι) :
    (f.B * f.V) i j = (1-f.h i-f.h j) * f.V i j := by
  have ha : f.A * f.V = f.V * f.H := by
    rw [A, R, transpose_mul, f.Tt, Matrix.mul_assoc, Matrix.mul_assoc f.T,
      f.vt, Matrix.mul_one, Matrix.mul_assoc, f.TT]
  rw [B, Matrix.sub_mul, ha, Matrix.sub_mul, Matrix.one_mul, H, sub_apply,
    sub_apply, diagonal_mul, mul_diagonal]
  ring

theorem commute_difference :
    energy (f.T * (f.B * f.V) - f.B * f.R) ≤ energy (f.N - f.K * f.V) := by
  rw [energy_entries, energy_entries]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [R, ← Matrix.mul_assoc f.B, sub_apply, T, diagonal_mul, mul_diagonal,
    f.bv_entry, sub_apply, N, K, mul_diagonal, diagonal_mul]
  linarith only [mul_le_mul_of_nonneg_left (f.gamma_sq i j) (sq_nonneg (f.V i j))]

/-- The second estimate of (4). The hypotheses are the first estimate and
the contraction bound for ΔJ. All energies are squared Frobenius norms. -/
theorem bt_bound (hbr : energy (f.B * f.R) ≤ 4 * energy f.Δ)
    (hd : energy f.D ≤ energy f.Δ) : energy (f.B * f.T) ≤ 16 * energy f.Δ := by
  have hb : energy (f.B * f.T) = energy (f.T * (f.B * f.V)) := by
    rw [← energy_transpose (f.B * f.T), transpose_mul, f.Tt, f.Bt,
      ← Matrix.mul_assoc f.T, energy_right f.tv]
  rw [hb]
  have h := energy_add_le (f.T * (f.B * f.V) - f.B * f.R) (f.B * f.R)
  rw [sub_add_cancel] at h
  linarith only [h, hbr, hd, f.commute_difference, f.commute_energy]

end
end ATG.Frame
