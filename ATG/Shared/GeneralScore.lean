import ATG.Shared.ReductionSpec
import Mathlib.Topology.Instances.Matrix

/-! The right limit of the diagonal estimate includes zero singular values. -/
namespace ATG.Shared
open Matrix Head Compression

private theorem nonneg_diagonal_score (diag : DiagScore) (P : Big) (c : Vec) (E : Three)
    (hp : Projector P 2) (hc : ∀ i, 0 ≤ c i) :
    score ((1-P) * cross (diagonal c) E) ≤ 4 := by
  let X (t : ℝ) := (1-P) * cross (diagonal (fun i => c i + t)) E
  have hd : Continuous (fun t : ℝ => diagonal (fun i => c i + t)) :=
    (continuous_pi fun _ => continuous_const.add continuous_id).matrix_diagonal
  have hx : Continuous X := by
    apply continuous_const.matrix_mul
    apply continuous_matrix
    intro a b
    exact (hd.matrix_elem a.1 b.2).mul continuous_const
  have hs : Continuous (fun t => score (X t)) :=
    (continuous_const.mul hx.matrix_trace).sub (hx.matrix_transpose.matrix_mul hx).matrix_trace
  have hb : score (X 0) ≤ 4 := by
    apply le_of_tendsto (hs.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
    refine Filter.eventually_of_mem self_mem_nhdsWithin ?_
    intro t ht
    exact diag P (fun i => c i + t) E hp (fun i => add_pos_of_nonneg_of_pos (hc i) ht)
  simpa only [X, add_zero] using hb

theorem general_score (basis : ChangeBasis) (diag : DiagScore) : GeneralScore := by
  intro P C E hp
  obtain ⟨U,V,c,hu,_,hv,_,hc,hcv⟩ := exists_real_svd C
  obtain ⟨hq,he,_⟩ := basis P U V hp hu hv
  rw [he, Matrix.mul_assoc Uᵀ C V, hcv, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  exact nonneg_diagonal_score diag _ c _ hq hc

end ATG.Shared
