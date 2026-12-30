import ATG.SmallBase
import ATG.Norm

/-! An exact equality in the projection square rigidly determines the
support of its singular array. -/
namespace ATG.Strict
open Finset Matrix
noncomputable section

variable {ι : Type*} [Fintype ι]

private theorem vanish {X : Matrix ι ι ℝ} (h : energy X ≤ 0) : X = 0 := by
  have he := le_antisymm h (energy_nonneg X)
  rw [energy_entries] at he
  ext i j
  have hi := (sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg (fun _ _ =>
    sq_nonneg _))).mp he i (mem_univ i)
  exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
    hi j (mem_univ j))

variable [DecidableEq ι] (f : Frame ι)

def active (i : ι) : ℝ := if f.t i = 0 then 0 else 1

theorem active_le (i : ι) : active f i ≤ 1 := by unfold active; split <;> norm_num

private theorem d_zero (hl : energy f.Δ ≤ 0) : f.D = 0 :=
  vanish (f.d_bound.trans hl)

private theorem symm (hl : energy f.Δ ≤ 0) : f.Nᵀ = f.N := by
  have h : f.N = f.H-f.P := by
    have he := d_zero f hl
    unfold Frame.D at he
    rw [← neg_sub, neg_add_eq_zero] at he
    exact he.symm
  rw [h, transpose_sub, f.Ht, f.pt]

/-- The overlap matrix cannot move an active column to an inactive row. -/
theorem unmixed (hl : energy f.Δ ≤ 0) {i j : ι} (hi : f.t i = 0)
    (hv : f.V i j ≠ 0) : f.t j = 0 := by
  have he := congrArg (fun A : Matrix ι ι ℝ => A i j) (symm f hl)
  simp only [Frame.N, transpose_apply, Frame.K, Matrix.mul_diagonal, Frame.k,
    hi, zero_div, mul_zero] at he
  have hz := (mul_eq_zero.mp he.symm).resolve_left hv
  exact (div_eq_zero_iff.mp hz).resolve_right (by positivity)

private theorem br_zero (hl : energy f.Δ ≤ 0) : f.B*f.T = 0 := by
  apply vanish
  exact (f.bt_bound f.br_bound f.d_bound).trans (by linarith only [hl])

private theorem inactive (hl : energy f.Δ ≤ 0) {i : ι} (hi : f.t i = 0) :
    (f.H+f.A) i i = 0 := by
  have hr (j : ι) : f.R i j = 0 := by
    rw [Frame.R, Frame.T, Matrix.mul_diagonal]
    by_cases h : f.V i j = 0
    · rw [h, zero_mul]
    · rw [Frame.u, unmixed f hl hi h, zero_div, mul_zero]
  simp only [Matrix.add_apply, Frame.H, diagonal_apply_eq, Frame.h, hi, zero_pow
    (by decide : 2 ≠ 0), zero_div, Frame.A, Matrix.mul_apply, hr, zero_mul, sum_const_zero,
    zero_add]

private theorem active_diag (hl : energy f.Δ ≤ 0) (i : ι) : (f.H+f.A) i i = active f i := by
  unfold active
  split
  · exact inactive f hl ‹_›
  · rename_i hi
    have hu : f.u i ≠ 0 := div_ne_zero hi (f.epos i).ne'
    have hh := congrArg (fun A : Matrix ι ι ℝ => A i i) (br_zero f hl)
    simp only [Frame.T, Matrix.mul_diagonal, zero_apply] at hh
    have hz := (mul_eq_zero.mp hh).resolve_right hu
    rw [Frame.B, sub_apply, sub_apply, one_apply_eq] at hz
    rw [Matrix.add_apply]
    linarith only [hz]

/-- Each active coordinate contributes one unit to tr(H + A), whereas
inactive coordinates contribute zero. -/
theorem active_count (hl : energy f.Δ ≤ 0) :
    ∑ i, active f i = 2 * (trace f.P + trace f.N) := by
  have htrace : trace f.A = trace f.H := by
    rw [Frame.A, trace_mul_comm, f.RR]
  have h := congrArg trace (d_zero f hl)
  rw [Frame.D, trace_add, trace_sub, trace_zero] at h
  have he : trace (f.H + f.A) = ∑ i, active f i := by
    rw [trace]
    exact sum_congr rfl fun i _ => active_diag f hl i
  rw [← he, trace_add]
  linarith only [h, htrace]

end
end ATG.Strict
