import ATG.Optimum
import ATG.DiagEnergy

/-! Eliminate the ordinary matrix and the common scale. The resulting
polynomial test runs on a fixed compact domain even at the lower endpoint. -/
namespace ATG
open Matrix
noncomputable section
namespace Compression
variable {ι : Type*} [Fintype ι]

/-- The orthogonal projection onto the ordinary output space. -/
def Projector (P : Matrix ι ι ℝ) (m : ℕ) : Prop :=
  Pᵀ = P ∧ P*P = P ∧ trace P = (m:ℝ)

variable [DecidableEq ι]

theorem Projector.rank {P : Matrix ι ι ℝ} {m : ℕ} (hp : Projector P m) :
    P.rank = m := by
  let b := Pi.basisFun ℝ ι
  have h : LinearMap.IsProj (LinearMap.range (Matrix.toLin b b P)) (Matrix.toLin b b P) := by
    rw [LinearMap.isProj_range_iff_isIdempotentElem]
    exact (Matrix.toLin_mul b b b P P).symm.trans (congrArg (Matrix.toLin b b) hp.2.1)
  have ht : P.trace = (P.rank : ℝ) := by
    rw [← Matrix.trace_toLin_eq P b, P.rank_eq_finrank_range_toLin b b]
    exact h.trace
  exact_mod_cast ht.symm.trans hp.2.2

theorem eliminated {P : Matrix ι ι ℝ} {m : ℕ} (hp : Projector P m)
    (Y : Matrix ι ι ℝ) :
    score (P*(1-Y)+Y) = (m:ℝ)+score ((1-P)*Y) := by
  have he : P*(1-Y)+Y = P+(1-P)*Y := by noncomm_ring
  have hz : Pᵀ*((1-P)*Y) = 0 := by
    rw [hp.1, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, hp.2.1, sub_self, zero_mul]
  rw [he, score, score, trace_add, energy_add, hz, trace_zero,
    show energy P = (m:ℝ) by rw [energy, hp.1, hp.2.1, hp.2.2], hp.2.2]
  ring

theorem dominated {P M : Matrix ι ι ℝ} {m : ℕ} (hp : Projector P m) (hf : P*M = M)
    (Y : Matrix ι ι ℝ) : score (M+Y) ≤ (m:ℝ)+score ((1-P)*Y) := by
  have h := Diag.projected_gain hp.1 hp.2.1 hf Y
  have he := energy_split hp.1 hp.2.1 Y
  rw [hp.2.2, score] at h
  rw [score, score, show trace ((1-P)*Y) = trace Y - trace (P*Y) by
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub]]
  unfold score at h; linarith only [h,he]

omit [DecidableEq ι] in
private theorem score_iff (T : Matrix ι ι ℝ) {b : ℝ} (hb : 0 ≤ b) :
    (∀ a : ℝ, score (a • T) ≤ b) ↔ trace T ^ 2 ≤ b * energy T := by
  by_cases hz : T = 0
  · simp [hz, score, energy, hb]
  have ht := energy_positive hz
  simp only [score, trace_smul, smul_eq_mul, energy_smul]
  constructor
  · intro h
    have hl := h (trace T / energy T)
    field_simp at hl
    linarith only [hl]
  · intro h a
    apply le_of_mul_le_mul_left _ ht
    nlinarith only [h, sq_nonneg (trace T - a * energy T)]

omit [DecidableEq ι] in
private theorem rescale (C : Matrix ι ι ℝ) :
    ∃ a : ℝ, 0 < a ∧ energy (a • C) ≤ 1 := by
  have h := energy_nonneg C
  have hp : 0 < energy C + 1 := by linarith
  refine ⟨(energy C + 1)⁻¹, inv_pos.mpr hp, ?_⟩
  rw [energy_smul, inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos hp)]
  nlinarith only [h, sq_nonneg (energy C)]

/-- A closed, bounded set of projections and unit-ball factors. -/
def domain (ι : Type*) [Fintype ι] (m : ℕ) :
    Set (Matrix (ι × ι) (ι × ι) ℝ × Matrix ι ι ℝ × Matrix ι ι ℝ) :=
  {x | Projector x.1 m ∧ energy x.2.1 ≤ 1 ∧ energy x.2.2 ≤ 1}

omit [DecidableEq ι] in
theorem domain_compact (m : ℕ) : IsCompact (domain ι m) := by
  have hp : IsCompact {P : Matrix (ι × ι) (ι × ι) ℝ | Projector P m} := by
    apply (Escape.ball_compact (ι × ι) m).of_isClosed_subset
    · exact (isClosed_eq continuous_id.matrix_transpose continuous_id).inter
        ((isClosed_eq (continuous_id.matrix_mul continuous_id) continuous_id).inter
          (isClosed_eq continuous_id.matrix_trace continuous_const))
    · intro P h
      exact le_of_eq (show energy P = (m:ℝ) by rw [energy, h.1, h.2.1, h.2.2])
  exact hp.prod ((Escape.ball_compact ι 1).prod (Escape.ball_compact ι 1))

end Compression
open Compression
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem F_le_iff_projection {m : ℕ} (hm : m ≤ Fintype.card (ι × ι))
    {b : ℝ} (hb : 0 ≤ b) :
    F ι m ≤ (m:ℝ) + b ↔
      ∀ (P : Matrix (ι × ι) (ι × ι) ℝ) (C E : Matrix ι ι ℝ), Projector P m →
        let T := (1-P)*cross C E
        trace T ^ 2 ≤ b * energy T := by
  constructor
  · intro h P C E hp
    apply (score_iff _ hb).mp
    intro a
    have hr := (rank_mul_le_left P (1-cross (a • C) E)).trans hp.rank.le
    have hs := (score_le_F (a • C) E _ hr).trans h
    have he : cross (a • C) E = a • cross C E := by
      ext i j
      simp [cross, mul_assoc]
    rw [eliminated hp, he, Matrix.mul_smul] at hs
    exact le_of_add_le_add_left hs
  · intro h
    apply F_le
    intro C E M hr
    obtain ⟨P,hs,hp,hf,ht⟩ := exists_complement M m hr hm
    have hP : Projector P m := ⟨hs,hp,ht⟩
    apply (dominated hP hf _).trans
    apply add_le_add_left
    simpa using (score_iff _ hb).mpr (h P C E hP) 1

theorem F_le_iff_compact {m : ℕ} (hm : m ≤ Fintype.card (ι × ι))
    {b : ℝ} (hb : 0 ≤ b) :
    F ι m ≤ (m:ℝ) + b ↔ ∀ x ∈ domain ι m,
      let T := (1-x.1)*cross x.2.1 x.2.2
      trace T ^ 2 ≤ b * energy T := by
  rw [F_le_iff_projection hm hb]
  constructor
  · exact fun h x hx => h _ _ _ hx.1
  · intro h P C E hp
    obtain ⟨a,ha,hc⟩ := rescale C
    obtain ⟨d,hd,he⟩ := rescale E
    have hi := h (P,a • C,d • E) ⟨hp,hc,he⟩
    have hy : cross (a • C) (d • E) = (a*d) • cross C E := by
      ext i j
      simp only [cross, of_apply, smul_apply, smul_eq_mul]
      ring
    dsimp only at hi ⊢
    rw [hy, Matrix.mul_smul, trace_smul, smul_eq_mul, mul_pow, energy_smul,
      mul_left_comm b] at hi
    exact le_of_mul_le_mul_left hi (sq_pos_of_pos (mul_pos ha hd))

theorem F_three_iff_compact :
    F (Fin 3) 2 = 6 ↔ ∀ x ∈ domain (Fin 3) 2,
      let T := (1-x.1)*cross x.2.1 x.2.2
      trace T ^ 2 ≤ 4 * energy T := by
  rw [le_antisymm_iff, and_iff_left F_three.1]
  convert F_le_iff_compact (ι := Fin 3) (m := 2) (by decide) (b := 4) (by norm_num) using 2
  norm_num

end
end ATG
