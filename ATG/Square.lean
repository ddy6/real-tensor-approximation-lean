import ATG.Frame

/-! The exact projection square, in the left and right singular bases. -/
namespace ATG.Frame
open Matrix Finset
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Frame ι)

theorem trace_Q : trace f.Q = (Fintype.card ι : ℝ) - trace f.P := by
  rw [Q,trace_sub,trace_one]

theorem energy_Q : energy f.Q = trace f.Q := by rw [energy,Qt,QQ]

theorem energy_QE : energy (f.Q*f.E) = trace f.Q + energy (f.Q*f.Y) := by
  rw [energy_projection f.Qt f.QQ, Et, trace_mul_cycle, EE, Matrix.add_mul,
    Matrix.one_mul, trace_add, energy_projection f.Qt f.QQ, Yt, trace_mul_cycle f.Y f.Q f.Y]

theorem energy_JR : energy (f.J+f.R) = (Fintype.card ι : ℝ) + 2 * trace f.N := by
  rw [energy_add, energy, energy, Jt, JJ, trace_sub, trace_one, RR, trace_mul_comm f.J, RJ]
  ring

theorem mixed_QE : trace ((f.J+f.R)ᵀ*(f.Q*f.E)) =
    trace f.Q + trace ((f.Q*f.V)ᵀ * (f.Q*f.Y)) := by
  rw [transpose_add, Jt, Matrix.add_mul, trace_add, trace_mul_cycle' f.J, ← Matrix.mul_assoc,
      EJ, Matrix.one_mul, R, transpose_mul, Tt, ← Matrix.mul_assoc, trace_mul_cycle,
      ← Matrix.mul_assoc f.E, ET, transpose_mul, Qt, Matrix.mul_assoc f.Vᵀ f.Q,
      ← Matrix.mul_assoc f.Q, QQ, trace_mul_cycle' f.Vᵀ, Matrix.mul_assoc f.Y]

theorem square :
    (Fintype.card ι : ℝ) - energy (f.Q*(f.V-f.Y)) =
      2*trace f.P + 2*trace f.N - energy f.Δ := by
  rw [Δ,energy_sub,energy_JR,mixed_QE,energy_QE,Matrix.mul_sub,energy_sub,
    energy_right f.tv,energy_Q,trace_Q]
  ring

theorem projected (X : Matrix ι ι ℝ) (hx : f.P*X=X) :
    (Fintype.card ι : ℝ) - energy (f.V-(X+f.Y)) ≤
      2*trace f.P + 2*trace f.N - energy f.Δ := by
  have hz : f.Q * X = 0 := by rw [Q, Matrix.sub_mul, Matrix.one_mul, hx, sub_self]
  have hp := energy_split f.pt f.pp (f.V-(X+f.Y))
  have h : f.Q*(f.V-(X+f.Y)) = f.Q*(f.V-f.Y) := by
    rw [Matrix.mul_sub, Matrix.mul_add, hz, zero_add, Matrix.mul_sub]
  change energy (f.Q * (f.V-(X+f.Y))) + _ = _ at hp
  rw [← f.square, ← hp, h]
  linarith only [energy_nonneg (f.P*(f.V-(X+f.Y)))]

end
end ATG.Frame
