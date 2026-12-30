import ATG.Cancellation
import ATG.Norm
import ATG.Square
import ATG.Consequences

/-! The sharp square-root coefficient. -/
namespace ATG.Frame
open Matrix Finset
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Frame ι)

theorem trace_le_gain : trace f.N ≤ f.gain := by
  apply le_trans (le_abs_self _)
  have hh := trace_recombination f.V f.k (fun _ => 1) f.kpos (fun _ => by simp)
  rw [diagonal_one, Matrix.one_mul] at hh
  exact hh

theorem correction_le_gain :
    4*trace (f.H*f.N) - 4*trace (f.H*f.H*f.N) ≤ f.gain := by
  let d (i : ι) := 4*f.h i - 4*f.h i*f.h i
  have hd (i) : |d i| ≤ 1 := by
    rw [abs_le]
    dsimp [d]
    constructor <;> nlinarith only [f.hpos i, f.hle i, sq_nonneg (1-2*f.h i),
      mul_nonneg (f.hpos i) (sub_nonneg.mpr (f.hle i))]
  have he : 4*trace (f.H*f.N) - 4*trace (f.H*f.H*f.N) =
      trace (diagonal d * f.N) := by
    rw [Matrix.mul_assoc]
    simp only [H,trace,diag_apply,diagonal_mul,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    dsimp [d]
    ring
  rw [he]
  exact (le_abs_self _).trans (trace_recombination f.V f.k d f.kpos hd)

theorem trace_bound : f.W ≤ trace f.P + f.gain + 23*energy f.Δ := by
  have hx := energy_bound_trace (by norm_num : (0:ℝ)<4) f.hB_bound f.d_bound
  have hy := energy_bound_trace (by norm_num : (0:ℝ)<2) f.bA_bound f.d_bound
  rw [first_cancellation, second_cancellation]
  linarith only [hx,hy, f.correction_le_gain, f.bt_bound f.br_bound f.d_bound, f.d_bound,
    energy_nonneg (f.B*f.P), energy_nonneg (f.P*f.Δ)]

theorem A_form : f.A = f.V*f.H*f.Vᵀ := by
  rw [A,R,transpose_mul,Tt,← Matrix.mul_assoc,Matrix.mul_assoc f.V f.T, TT]

theorem envelope_data (g : Frame (ι × ι))
    (hp : ∀ a b, g.t a*g.t b = g.t (a.1,b.2)*g.t (b.1,a.2))
    (hv : ∀ a b, g.V a a*g.V b b = g.V (a.1,b.2) (b.1,a.2)*g.V (b.1,a.2) (a.1,b.2)) :
    (2*g.gain)^2 - 2*g.gain ≤ 2*trace g.P + 46*energy g.Δ := by
  have hw : (2*g.gain)^2 ≤ 2*g.W := by
    rw [W, B, A_form]
    exact recombine_trace g.V g.t g.pos hp hv g.vt g.tv
  linarith only [hw,g.trace_bound]

end
end ATG.Frame

namespace ATG
noncomputable section

def envelope (m : ℝ) :=
  let a := Real.sqrt (2*m+1/4)
  2*m + (1/2 + a) + (max (23-a) 0)^2 / 46

theorem bound_all {w L m s : ℝ} (hm : 0 ≤ m) (hL : 0 ≤ L)
    (hs : s ≤ 2*m+w-L) (hw : w^2-w ≤ 2*m+46*L) : s ≤ envelope m := by
  let a := Real.sqrt (2*m+1/4)
  let z := w - 1/2
  have ha : a^2 = 2*m+1/4 := Real.sq_sqrt (by positivity)
  have hz : z^2 ≤ a^2 + 46*L := by unfold z; linarith only [ha,hw]
  change s ≤ 2*m + (1/2 + a) + (max (23-a) 0)^2 / 46
  have hs' : s ≤ 2*m+z+1/2-L := by unfold z; linarith only [hs]
  rcases le_total a 23 with h|h
  · rw [max_eq_left (by linarith only [h] : 0 ≤ 23-a)]
    linarith only [hs',hz,sq_nonneg (z-23)]
  · rw [max_eq_right (by linarith only [h] : 23-a ≤ 0)]
    rcases le_total z a with hza|hza
    · linarith only [hs',hza,hL]
    · linarith only [hs',hz,mul_nonneg (sub_nonneg.mpr hza)
        (show 0 ≤ z+a-46 by linarith only [h,hza])]

end
end ATG
