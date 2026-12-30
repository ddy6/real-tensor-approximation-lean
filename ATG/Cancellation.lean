import ATG.Frame
import ATG.Recombine

/-! Cancellation of the first-order projection error in the sharp bound. -/
namespace ATG.Frame
open Matrix Finset
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Frame ι)

theorem energy_PJ : energy (f.P*f.J) = trace ((1-f.H)*f.P) := by
  rw [energy_projection f.pt f.pp, Jt, trace_mul_cycle, JJ]

theorem energy_PR : energy (f.P*f.R) = trace (f.A*f.P) := by
  rw [energy_projection f.pt f.pp, trace_mul_cycle, A]

theorem BP_trace :
    trace (f.B*f.P) = 2 * trace (f.P*f.D) - energy (f.P*f.Δ) := by
  have ha : f.P*f.R = f.P*f.Δ-f.P*f.J := by rw [PΔ, add_sub_cancel_left]
  have he := f.energy_PR
  have hx : trace ((f.P*f.Δ)ᵀ * (f.P*f.J)) = trace (f.P*f.D) := by
    rw [← trace_transpose, transpose_mul, transpose_transpose, transpose_mul f.P f.J,
      Jt, f.pt, ← Matrix.mul_assoc, Matrix.mul_assoc f.J f.P, f.pp, trace_mul_cycle,
      ΔJ, trace_mul_comm]
  rw [ha,energy_sub,hx,energy_PJ] at he
  rw [B,Matrix.sub_mul, trace_sub]
  linarith only [he]

theorem energy_N : energy f.N = trace f.H - energy f.H := by
  rw [← RJ, energy, transpose_mul, Jt, ← Matrix.mul_assoc,
    Matrix.mul_assoc f.J f.Rᵀ, RR, trace_mul_cycle, JJ,
    Matrix.sub_mul, Matrix.one_mul, trace_sub, energy, Ht]

theorem HD_trace : trace f.H = trace f.P - 2*trace (f.P*f.D) + energy f.D +
    2*trace (f.H*f.N) := by
  have h : f.P - f.D = f.H - f.N := by rw [D]; noncomm_ring
  have he := congrArg energy h
  have ep : energy f.P = trace f.P := by rw [energy, f.pt, f.pp]
  rw [energy_sub,energy_sub,ep,f.pt,Ht,energy_N] at he
  linarith only [he]

theorem BN_trace : trace (f.B*f.N) = trace f.N - 2*trace (f.H*f.N) := by
  rw [B,Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul,AN,trace_sub,trace_sub,
    trace_mul_comm f.N f.H]; ring

theorem first_cancellation : f.W =
    trace f.P + trace f.N - trace (f.B*f.D) + energy f.D - energy (f.P*f.Δ) := by
  have he : trace (f.H*f.B) =
      trace (f.B*f.P)+trace (f.B*f.N)-trace (f.B*f.D) := by
    rw [trace_mul_comm f.H, D, Matrix.mul_add, Matrix.mul_sub, trace_add, trace_sub]
    ring
  rw [W, he, BP_trace, BN_trace, HD_trace]
  ring


theorem skew_cancel : trace ((f.B*f.H-f.H*f.B)*f.D) =
    trace ((f.B*f.H-f.H*f.B)*f.N) := by
  let S := f.B*f.H-f.H*f.B
  have hS : Sᵀ = -S := by simp [S]
  have hz : trace (S*(f.P-f.H)) = 0 := by
    have h := trace_transpose (S*(f.P-f.H))
    rw [transpose_mul, transpose_sub, f.pt, Ht, hS, Matrix.mul_neg, trace_neg,
      trace_mul_comm (f.P-f.H)] at h
    linarith only [h]
  change trace (S*f.D) = trace (S*f.N)
  rw [D,Matrix.mul_add,trace_add,hz,zero_add]

theorem BB : f.B*f.B = f.B - f.B*f.H - f.B*f.A := by
  conv_lhs => rhs; rw [B]
  rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one]

theorem HBN_trace : trace (f.H*f.B*f.N) =
    trace (f.H*f.N) - 2*trace (f.H*f.H*f.N) := by
  rw [Matrix.mul_assoc, B, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, AN,
    Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc f.H f.N f.H, trace_mul_cycle f.H f.N f.H]
  ring

theorem BBN_trace :
    trace (f.B*f.B*f.N) + trace ((f.B*f.H-f.H*f.B)*f.D) =
      trace f.N - (4*trace (f.H*f.N) - 4*trace (f.H*f.H*f.N)) := by
  rw [skew_cancel, BB, Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul,
    Matrix.mul_assoc f.B f.A, AN, ← Matrix.mul_assoc f.B f.N, trace_sub, trace_sub,
    trace_sub, trace_mul_cycle f.B f.N, HBN_trace, BN_trace]
  ring

theorem second_cancellation :
    trace (f.B*f.D) = energy (f.B*f.P) - energy (f.B*f.T) +
      (trace f.N - (4*trace (f.H*f.N) - 4*trace (f.H*f.H*f.N))) +
      trace (f.H*f.B*f.D) + trace (f.B*f.A*f.D) := by
  have hgen (X : Matrix ι ι ℝ) (hx : Xᵀ=X) :
      energy (f.B*X) = trace (f.B*f.B*(X*X)) := by
    rw [energy, transpose_mul, hx, Bt, ← Matrix.mul_assoc, Matrix.mul_assoc X f.B,
      trace_mul_cycle X (f.B*f.B) X, trace_mul_comm (X*X)]
  have he : trace (f.B*f.B*f.D) = trace (f.B*f.B*f.P) -
      trace (f.B*f.B*f.H) + trace (f.B*f.B*f.N) := by
    rw [D, Matrix.mul_add, Matrix.mul_sub, trace_add, trace_sub]
  conv_lhs at he => rw [BB,Matrix.sub_mul,Matrix.sub_mul,trace_sub,trace_sub]
  have hn := f.BBN_trace
  rw [Matrix.sub_mul,trace_sub] at hn
  rw [hgen _ f.pt,hgen _ f.Tt,f.pp,TT]
  linarith only [he,hn]

end
end ATG.Frame
