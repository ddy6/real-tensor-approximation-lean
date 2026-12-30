import ATG.Shared.ReductionSpec

/-! Realizing a rank-two orthogonal projector by two orthonormal columns. -/
namespace ATG.Shared
open Matrix Compression

theorem factor_P : FactorP := by
  intro P hP
  let b := EuclideanSpace.basisFun Grid ℝ
  let f := Matrix.toLin b.toBasis b.toBasis P
  let S := LinearMap.range f
  have hd : Module.finrank ℝ S = 2 :=
    (P.rank_eq_finrank_range_toLin b.toBasis b.toBasis).symm.trans hP.rank
  let c : OrthonormalBasis J ℝ S := (stdOrthonormalBasis ℝ S).reindex (finCongr hd)
  let X : Basis2 := LinearMap.toMatrix c.toBasis b.toBasis S.subtype
  have hX : Xᵀ * X = 1 := by
    ext i j
    simp only [X, mul_apply, transpose_apply, one_apply, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.repr_apply_apply, Submodule.subtype_apply,
      real_inner_comm (c i : EuclideanSpace ℝ Grid)]
    rw [b.sum_inner_mul_inner]
    exact c.inner_eq_ite i j
  refine ⟨X, hX, ?_⟩
  have hf : LinearMap.IsProj S f := by
    apply (LinearMap.isProj_range_iff_isIdempotentElem f).mpr
    exact (Matrix.toLin_mul b.toBasis b.toBasis b.toBasis P P).symm.trans
      (congrArg (Matrix.toLin b.toBasis b.toBasis) hP.2.1)
  have hfix : P * X = X := by
    apply (Matrix.toLin c.toBasis b.toBasis).injective
    rw [Matrix.toLin_mul c.toBasis b.toBasis b.toBasis]
    unfold X
    rw [Matrix.toLin_toMatrix]
    exact LinearMap.ext fun x => hf.map_id x x.property
  -- The coordinate map into the range is the transpose of its inclusion.
  let Y := LinearMap.toMatrix b.toBasis c.toBasis f.rangeRestrict
  have hXY : X * Y = P := by
    unfold X Y
    rw [← LinearMap.toMatrix_comp b.toBasis c.toBasis b.toBasis]
    exact LinearMap.toMatrix_toLin b.toBasis b.toBasis P
  have hY : Xᵀ = Y := by
    have ht := congrArg Matrix.transpose hfix
    rw [transpose_mul, hP.1, ← hXY, ← Matrix.mul_assoc, hX, Matrix.one_mul] at ht
    exact ht.symm
  rw [hY, hXY]

end ATG.Shared
