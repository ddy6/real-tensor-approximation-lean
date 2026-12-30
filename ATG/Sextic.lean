import ATG.Compression
import ATG.PartialTrace
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Eliminate the second crossed factor by a scaled completion of squares.
The resulting polynomial inequality is meaningful even at a singular Gram
matrix. A strict violation of the target has an invertible Gram matrix. -/

namespace ATG
open Matrix
noncomputable section

namespace Compression
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A nonzero entry of E singles out a scalar multiple of C as a submatrix. -/
theorem rank_cross_ge (C E : Matrix ι ι ℝ) (j k : ι) (hne : E j k ≠ 0) :
    C.rank ≤ (cross C E).rank := by
  let U := (1 : Matrix (ι × ι) (ι × ι) ℝ).submatrix (fun i => (i,j)) (Equiv.refl _)
  let V := (1 : Matrix (ι × ι) (ι × ι) ℝ).submatrix (Equiv.refl _) (fun l => (k,l))
  have he : (E j k)⁻¹ • (U * cross C E * V) = C := by
    dsimp only [U,V]
    rw [one_submatrix_mul, mul_submatrix_one]
    ext i l
    change (E j k)⁻¹ * (C i l * E j k) = C i l
    field_simp
  have hr := rank_mul_le_right ((E j k)⁻¹ • (1 : Matrix ι ι ℝ)) (U * cross C E * V)
  rw [Matrix.smul_mul, Matrix.one_mul, he] at hr
  exact hr.trans ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))

/-- The projected map is injective in the second factor when the rank of
the first exceeds the entire dimension discarded by the projection. -/
theorem gram_det_pos {P : Matrix (ι × ι) (ι × ι) ℝ} {m : ℕ} (hp : Projector P m)
    (C : Matrix ι ι ℝ) (hc : m < C.rank) :
    let T := (1-P) * cross C 1
    0 < (ptr (Tᵀ*T)).det := by
  let T := (1-P) * cross C 1
  let A := ptr (Tᵀ*T)
  have ha : 0 ≤ A.det := (ptr_gram_posSemidef T).det_nonneg
  refine lt_of_le_of_ne ha ?_
  intro hz
  obtain ⟨v,hv,hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz.symm
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  let E : Matrix ι ι ℝ := Matrix.of fun i _ => v i
  have he : A * E = 0 := by
    ext i k
    exact congrFun hAv i
  have hy : (1-P) * cross C E = 0 := by
    by_contra hn
    have h := energy_positive hn
    rw [energy_cross] at h
    change 0 < trace (Eᵀ * A * E) at h
    rw [Matrix.mul_assoc, he, Matrix.mul_zero, trace_zero] at h
    exact lt_irrefl _ h
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hy
  have hr := rank_cross_ge C E j j hj
  rw [hy] at hr
  exact hc.not_ge (hr.trans ((rank_mul_le_left _ _).trans hp.rank.le))

private theorem adjugate_pairing (A B E : Matrix ι ι ℝ) :
    trace (Eᵀ * A * (A.adjugate * Bᵀ)) = A.det * trace (B*E) := by
  rw [Matrix.mul_assoc Eᵀ A, ← Matrix.mul_assoc A, mul_adjugate,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, trace_smul, smul_eq_mul,
    ← trace_transpose (Eᵀ * Bᵀ), transpose_mul, transpose_transpose, transpose_transpose]

/-- Clearing the determinant gives a polynomial completion of squares
without dividing by a potentially vanishing quantity. -/
theorem scaled_square (A B E : Matrix ι ι ℝ) (ha : Aᵀ = A) :
    let D := A.adjugate * Bᵀ
    trace ((D - A.det • E)ᵀ * A * (D - A.det • E)) =
      A.det * (trace (B * A.adjugate * Bᵀ) -
        A.det * (2 * trace (B*E) - trace (Eᵀ*A*E))) := by
  have he : trace ((A.adjugate * Bᵀ)ᵀ * A * E) = A.det * trace (B*E) := by
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, ha,
      ← Matrix.mul_assoc]
    exact adjugate_pairing A B E
  dsimp only
  rw [Matrix.mul_assoc B A.adjugate Bᵀ]
  simp only [transpose_sub, transpose_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul, he,
    adjugate_pairing]
  ring

/-- Testing against the unscaled adjugate solution gives the necessary
inequality, including at singular Gram matrices. -/
theorem adjugate_bound (Q : Matrix (ι × ι) (ι × ι) ℝ) (C : Matrix ι ι ℝ)
    {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ E, trace (Q * cross C E) ^ 2 ≤ b * energy (Q * cross C E)) :
    let T := Q * cross C 1
    let B := ptr T
    let A := ptr (Tᵀ*T)
    trace (B * A.adjugate * Bᵀ) ≤ b * A.det := by
  let T := Q * cross C 1
  let B := ptr T
  let A := ptr (Tᵀ*T)
  let D := A.adjugate * Bᵀ
  have hh := h D
  rw [trace_cross, energy_cross] at hh
  change trace (B*D) ^ 2 ≤ b * trace (Dᵀ * A * D) at hh
  rw [show trace (Dᵀ * A * D) = A.det * trace (B*D) from adjugate_pairing A B D,
    ← mul_assoc b A.det, sq] at hh
  change trace (B * A.adjugate * Bᵀ) ≤ b * A.det
  rw [Matrix.mul_assoc]
  by_contra! hn
  have hp : 0 < trace (B*D) :=
    lt_of_le_of_lt (mul_nonneg hb (ptr_gram_posSemidef T).det_nonneg) hn
  exact hn.not_ge (le_of_mul_le_mul_right hh hp)

/-- A positive Gram determinant makes the polynomial test sufficient for
the projected score bound, uniformly over the eliminated factor E. -/
theorem score_of_adjugate_bound (Q : Matrix (ι × ι) (ι × ι) ℝ) (C E : Matrix ι ι ℝ)
    {b : ℝ} (hd : 0 < (ptr ((Q * cross C 1)ᵀ * (Q * cross C 1))).det)
    (h : let T := Q * cross C 1
         let B := ptr T
         let A := ptr (Tᵀ*T)
         trace (B * A.adjugate * Bᵀ) ≤ b * A.det) :
    score (Q * cross C E) ≤ b := by
  let T := Q * cross C 1
  let B := ptr T
  let A := ptr (Tᵀ*T)
  let D := A.adjugate * Bᵀ
  have hh := ptr_gram_nonneg T (D - A.det • E)
  change 0 ≤ trace ((D - A.det • E)ᵀ * A * (D - A.det • E)) at hh
  rw [scaled_square A B E (ptr_gram_symm T)] at hh
  rw [score, trace_cross, energy_cross]
  change 2 * trace (B*E) - trace (Eᵀ*A*E) ≤ b
  apply le_of_mul_le_mul_left _ hd
  rw [mul_comm _ b]
  exact (sub_nonneg.mp (nonneg_of_mul_nonneg_right hh hd)).trans h

omit [DecidableEq ι] in
theorem ptr_smul (s : ℝ) (T : Matrix (ι × ι) (ι × ι) ℝ) :
    ptr (s • T) = s • ptr T := by
  ext i j
  simp only [ptr, of_apply, smul_apply, smul_eq_mul, Finset.mul_sum]

open SmallCoordinates

/-- The polynomial whose sign determines the projected score test. -/
def sextic (b : ℝ) (P : Big) (C : Mat) : ℝ :=
  let T := (1-P) * cross C 1
  let B := ptr T
  let A := ptr (Tᵀ*T)
  b * A.det - trace (B * A.adjugate * Bᵀ)

/-- Homogeneity holds at every scale, including zero and negative scales. -/
theorem sextic_smul (b s : ℝ) (P : Big) (C : Mat) :
    sextic b P (s • C) = s^6 * sextic b P C := by
  have hc : cross (s • C) (1 : Mat) = s • cross C 1 := by
    ext i j
    simp [cross, mul_assoc]
  simp only [sextic, hc, Matrix.mul_smul, Matrix.smul_mul, transpose_smul,
    ptr_smul, det_smul, adjugate_smul, trace_smul, smul_eq_mul,
    show Fintype.card I = 3 by decide]
  ring

def sexticDomain : Set (Big × Mat) :=
  {z | Projector z.1 2 ∧ energy z.2 ≤ 1}

theorem sexticDomain_compact : IsCompact sexticDomain := by
  have he : sexticDomain =
      (fun z : Big × Mat × Mat => (z.1,z.2.1)) '' domain (Fin 3) 2 := by
    ext z
    constructor
    · intro hz
      exact ⟨(z.1,z.2,0),⟨hz.1,hz.2,by simp [energy]⟩,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨hz.1,hz.2.1⟩
  rw [he]
  exact (domain_compact 2).image (continuous_fst.prodMk continuous_snd.fst)

end Compression

open Compression SmallCoordinates

/-- Uniform upper bounds at and above six have an equivalent test on
a rank-two projector and a single factor in the unit ball. -/
theorem F_three_le_iff_sextic {b : ℝ} (hb : 4 ≤ b) :
    F (Fin 3) 2 ≤ 2+b ↔ ∀ (P : Big) (C : Mat), Projector P 2 → energy C ≤ 1 →
      let T := (1-P) * cross C 1
      let B := ptr T
      let A := ptr (Tᵀ*T)
      trace (B * A.adjugate * Bᵀ) ≤ b * A.det := by
  constructor
  · intro h P C hp _
    have hb' : 0 ≤ b := by linarith only [hb]
    have hF : F (Fin 3) 2 ≤ ((2:ℕ):ℝ) + b := by simpa using h
    have he := (F_le_iff_projection (m := 2) (by decide) hb').mp hF
    exact adjugate_bound (1-P) C hb' (fun E => he P C E hp)
  · intro h
    apply F_le
    intro C E M hr
    by_contra! hv
    obtain ⟨X,Y,hX,_,hxy⟩ := Escape.normalize C E (le_refl (energy (cross C E)))
    rw [← hxy] at hv
    have hi : 6 ≤ score (M + cross X Y) := by linarith only [hb,hv]
    have hx := (ranks_at_six X Y M hr hi).2.1
    obtain ⟨P,hs,hi,hf,ht⟩ := exists_complement M 2 hr (by decide)
    have hp : Projector P 2 := ⟨hs,hi,ht⟩
    have hd := gram_det_pos hp X (by omega)
    have hu := score_of_adjugate_bound (1-P) X Y hd (h P X hp hX)
    have hw := dominated hp hf (cross X Y)
    norm_num at hw
    exact hv.not_ge (hw.trans (add_le_add_left hu 2))

/-- The equality question as a polynomial inequality with no remaining
ordinary correction or second crossed factor. -/
theorem F_three_iff_sextic :
    F (Fin 3) 2 = 6 ↔ ∀ (P : Big) (C : Mat), Projector P 2 → energy C ≤ 1 →
      let T := (1-P) * cross C 1
      let B := ptr T
      let A := ptr (Tᵀ*T)
      trace (B * A.adjugate * Bᵀ) ≤ 4 * A.det := by
  rw [le_antisymm_iff, and_iff_left F_three.1, ← F_three_le_iff_sextic (b := 4) le_rfl]
  norm_num

theorem F_three_iff_sextic_nonneg :
    F (Fin 3) 2 = 6 ↔ ∀ z ∈ sexticDomain, 0 ≤ sextic 4 z.1 z.2 := by
  rw [F_three_iff_sextic]
  constructor
  · exact fun h z hz => sub_nonneg.mpr (h _ _ hz.1 hz.2)
  · exact fun h P C hp hc => sub_nonneg.mp (h (P,C) ⟨hp,hc⟩)

end
end ATG
