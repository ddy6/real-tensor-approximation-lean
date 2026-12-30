import ATG.Shared.ReductionSpec

/-! Using the normalized head inside an orthogonal split. -/
namespace ATG.Shared
open Matrix Head Compression
open scoped Kronecker
noncomputable section

set_option maxHeartbeats 1800000 in
theorem tail_expansion : TailExpansion := by
  intro f _ h
  unfold HeadData.P
  rw [Matrix.mul_assoc, trace_mul_comm f.X]
  simp [q, HeadData.S, HeadData.V, unit, trace, Matrix.mul_apply, mulVec, dotProduct,
    Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_succ, kroneckerMap_apply, vecMulVec]
  ring

private theorem missed (X : Basis2) (a b : ℝ) (ht : Xᵀ*X = 1)
    (hp : (X*Xᵀ) *ᵥ flat (skew a b) = 0) :
    ∀ i : J, a*X (0,1) i = b*X (1,0) i := by
  have hu := congrArg (Xᵀ *ᵥ ·) hp
  dsimp only at hu
  rw [mulVec_mulVec, ← Matrix.mul_assoc, ht, Matrix.one_mul, mulVec_zero] at hu
  intro i
  have hi := congrFun hu i
  simp [flat, skew, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ] at hi
  linarith only [hi]

theorem cut_score (fact : FactorP) (normal : NormalHead) : CutScore := by
  intro P C E a b d hp hb hab hs hc hz
  obtain ⟨X,hX,hpX⟩ := fact P hp
  let f : HeadData := ⟨a,b,X⟩
  have hf : f.Good := ⟨hb,hab,hs,hX,missed X a b hX (by rw [hpX]; exact hz)⟩
  have he : unit 2 ⬝ᵥ unit 2 = 1 := by simp [unit]
  obtain ⟨h,hh,hscore⟩ := Tail.split_cross_le hp.1 hp.2.1 he C E
  have hcross : cross (C*cut) E = cross f.dx (d • E) := by
    rw [hc]
    ext i j
    change (d • D a b) i.1 j.2 * E i.2 j.1 = D a b i.1 j.2 * (d • E) i.2 j.1
    simp only [smul_apply, smul_eq_mul]
    ring
  have hfP : P = f.P := hpX.symm
  unfold cut at hcross
  rw [hcross,hfP,tail_expansion f hf] at hscore
  rw [hfP]
  linarith only [normal f hf (d • E) h hh,hscore]
end
end ATG.Shared
