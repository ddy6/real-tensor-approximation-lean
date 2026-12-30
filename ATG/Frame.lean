import ATG.Energy
import Mathlib.Data.Real.Sqrt

/-! Diagonal scaling of a real singular-value array, including zero entries. -/
namespace ATG
open Matrix Finset
noncomputable section

structure Frame (ι : Type*) [Fintype ι] [DecidableEq ι] where
  V : Matrix ι ι ℝ
  P : Matrix ι ι ℝ
  t : ι → ℝ
  vt : Vᵀ * V = 1
  tv : V * Vᵀ = 1
  pt : Pᵀ = P
  pp : P*P = P
  pos : ∀ a, 0 ≤ t a

namespace Frame
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Frame ι)

def e (i : ι) := Real.sqrt (1+f.t i ^ 2)
def j (i : ι) := 1 / f.e i
def u (i : ι) := f.t i / f.e i
def h (i : ι) := f.t i ^ 2 / (1+f.t i ^ 2)
def k (i : ι) := f.t i / (1+f.t i ^ 2)

def Y := diagonal f.t
def J := diagonal f.j
def E := diagonal f.e
def T := diagonal f.u
def H := diagonal f.h
def K := diagonal f.k
def Q := 1-f.P
def R := f.V*f.T
def N := f.V*f.K
def A := f.R*f.Rᵀ
def B := 1-f.H-f.A
def D := f.P-f.H+f.N
def Δ := f.J+f.R-f.Q*f.E
def W := trace f.H + trace (f.H*f.B)
def gain := ∑ i, f.k i * |f.V i i|

theorem epos (i : ι) : 0 < f.e i := by unfold e; positivity
theorem esq (i : ι) : f.e i ^ 2 = 1 + f.t i ^ 2 := Real.sq_sqrt (by positivity)
theorem jsq (i : ι) : f.j i ^ 2 = 1-f.h i := by
  rw [j, div_pow, esq, h]
  field_simp
  ring
theorem usq (i : ι) : f.u i ^ 2 = f.h i := by rw [u, div_pow, esq]; rfl
theorem hpos (i : ι) : 0 ≤ f.h i := by unfold h; positivity
theorem hle (i : ι) : f.h i ≤ 1 := by linarith only [f.jsq i, sq_nonneg (f.j i)]
theorem kpos (i : ι) : 0 ≤ f.k i := div_nonneg (f.pos i) (by positivity)
theorem uj (i : ι) : f.u i * f.j i = f.k i := by
  rw [u,j,div_mul_div_comm,mul_one,← sq,esq]; rfl
theorem ksq (i : ι) : f.k i ^ 2 = f.h i * (1-f.h i) := by
  rw [← f.uj, mul_pow, f.usq, f.jsq]

@[simp] theorem Jt : f.Jᵀ = f.J := diagonal_transpose _
@[simp] theorem Tt : f.Tᵀ = f.T := diagonal_transpose _
@[simp] theorem Kt : f.Kᵀ = f.K := diagonal_transpose _
@[simp] theorem Ht : f.Hᵀ = f.H := diagonal_transpose _
@[simp] theorem Et : f.Eᵀ = f.E := diagonal_transpose _
@[simp] theorem Yt : f.Yᵀ = f.Y := diagonal_transpose _
@[simp] theorem Qt : f.Qᵀ = f.Q := by simp [Q,f.pt]
@[simp] theorem At : f.Aᵀ = f.A := by simp [A]
@[simp] theorem Bt : f.Bᵀ = f.B := by simp [B]
theorem QQ : f.Q*f.Q = f.Q := by
  rw [Q,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,f.pp,sub_self,sub_zero]

theorem JJ : f.J*f.J = 1-f.H := by
  rw [J,H,diagonal_mul_diagonal, ← diagonal_one, diagonal_sub]
  congr 1
  funext i
  exact (sq _).symm.trans (f.jsq i)
theorem TT : f.T*f.T = f.H := by
  rw [T,H,diagonal_mul_diagonal]
  congr 1
  funext i
  exact (sq _).symm.trans (f.usq i)
theorem TJ : f.T*f.J = f.K := by
  rw [T,J,K,diagonal_mul_diagonal]; exact congrArg diagonal (funext f.uj)
theorem EJ : f.E*f.J = 1 := by
  rw [E,J,diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  simp [j,(f.epos i).ne']
theorem ET : f.E*f.T = f.Y := by
  rw [E,T,Y,diagonal_mul_diagonal]
  congr 1
  funext i
  rw [u]; have h := f.epos i; field_simp
theorem EE : f.E*f.E = 1+f.Y*f.Y := by
  rw [E,Y,diagonal_mul_diagonal,diagonal_mul_diagonal, ← diagonal_one, diagonal_add]
  congr 1
  funext i
  simpa only [sq] using f.esq i
theorem HJ : f.H*f.J = f.J*f.H := by
  rw [H,J,diagonal_mul_diagonal,diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _
theorem RJ : f.R*f.J = f.N := by rw [R, Matrix.mul_assoc, TJ]; rfl
theorem RR : f.Rᵀ*f.R = f.H := by
  rw [R, transpose_mul, Tt, ← Matrix.mul_assoc, Matrix.mul_assoc f.T, f.vt, Matrix.mul_one, TT]
theorem AN : f.A * f.N = f.N * f.H := by
  rw [A,← f.RJ,← Matrix.mul_assoc,Matrix.mul_assoc f.R f.Rᵀ,RR,
    Matrix.mul_assoc, HJ, ← Matrix.mul_assoc]
theorem ΔJ : f.Δ*f.J = f.D := by
  rw [Δ,Matrix.sub_mul,Matrix.add_mul, JJ, RJ, Matrix.mul_assoc, EJ, Matrix.mul_one,Q,D]
  noncomm_ring
theorem PΔ : f.P*f.Δ = f.P*f.J+f.P*f.R := by
  have h : f.P*f.Q = 0 := by rw [Q,Matrix.mul_sub,Matrix.mul_one,f.pp,sub_self]
  rw [Δ,Matrix.mul_sub,Matrix.mul_add,← Matrix.mul_assoc,h,Matrix.zero_mul,sub_zero]

end Frame
end
end ATG
