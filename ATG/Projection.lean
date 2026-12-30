import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Padding the ordinary range and constructing the orthogonal image projection. -/

namespace ATG
open Matrix Module Submodule
open scoped Matrix InnerProductSpace
noncomputable section

/-- A subspace may be padded to any intermediate dimension. -/
theorem pad_subspace {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (S : Submodule ℝ E) (m : ℕ) (hr : finrank ℝ S ≤ m) (hm : m ≤ finrank ℝ E) :
    ∃ T : Submodule ℝ E, S ≤ T ∧ finrank ℝ T = m := by
  induction m, hr using Nat.le_induction with
  | base => exact ⟨S, le_rfl, rfl⟩
  | succ n _ ih =>
    obtain ⟨T, hST, hT⟩ := ih (Nat.le_of_succ_le hm)
    obtain ⟨x, hx⟩ := T.exists_of_finrank_lt (by omega)
    have hxt : x ∉ T := by simpa using hx 1 one_ne_zero
    have hx0 : x ≠ 0 := fun h => hxt (h.symm ▸ T.zero_mem)
    refine ⟨T ⊔ ℝ ∙ x, hST.trans le_sup_left, ?_⟩
    have hd := T.finrank_sup_add_finrank_inf_eq (ℝ ∙ x)
    rw [(Submodule.disjoint_span_singleton_of_notMem hxt).eq_bot, finrank_bot,
      add_zero, hT, finrank_span_singleton hx0] at hd
    exact hd

/-- Every ordinary term with rank at most the budget admits an orthogonal
projection that fixes its image and has trace exactly the budget. -/
theorem exists_complement {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (m : ℕ) (hr : M.rank ≤ m) (hm : m ≤ Fintype.card ι) :
    ∃ P : Matrix ι ι ℝ, Pᵀ = P ∧ P * P = P ∧ P * M = M ∧ P.trace = (m : ℝ) := by
  let b := EuclideanSpace.basisFun ι ℝ
  let f := Matrix.toLin b.toBasis b.toBasis M
  have hd : finrank ℝ (LinearMap.range f) ≤ m :=
    (M.rank_eq_finrank_range_toLin b.toBasis b.toBasis) ▸ hr
  obtain ⟨T, hT, he⟩ := pad_subspace (LinearMap.range f) m hd
    (by rwa [finrank_euclideanSpace])
  let p : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι := T.starProjection.toLinearMap
  have hp : LinearMap.IsProj T p :=
    ⟨T.starProjection_apply_mem, fun _ hx => Submodule.starProjection_eq_self_iff.mpr hx⟩
  let P := LinearMap.toMatrix b.toBasis b.toBasis p
  have hP : Matrix.toLin b.toBasis b.toBasis P = p := Matrix.toLin_toMatrix _ _ _
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [P, Matrix.transpose_apply, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.repr_apply_apply]
    rw [real_inner_comm]
    exact T.inner_starProjection_left_eq_right _ _
  · apply (Matrix.toLin b.toBasis b.toBasis).injective
    rw [Matrix.toLin_mul b.toBasis b.toBasis b.toBasis, hP]
    exact hp.isIdempotentElem.eq
  · apply (Matrix.toLin b.toBasis b.toBasis).injective
    rw [Matrix.toLin_mul b.toBasis b.toBasis b.toBasis, hP]
    exact LinearMap.ext fun x => hp.map_id _ (hT (LinearMap.mem_range_self f x))
  · rw [← Matrix.trace_toLin_eq P b.toBasis, hP, hp.trace, he]

end
end ATG
