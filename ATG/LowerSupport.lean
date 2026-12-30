import ATG.LowerCore

/-! A square S × S and the two arms R × T and T × R.
R is marked inside S, and T is disjoint from S. -/
namespace ATG.Lower
open Matrix Finset
noncomputable section
variable {ι : Type*} [DecidableEq ι]

def support (S R T : Finset ι) := S ×ˢ S ∪ R ×ˢ T ∪ T ×ˢ R
def leakage (S R T : Finset ι) := (S \ R) ×ˢ T ∪ T ×ˢ R
def weight (R T : Finset ι) (q : ℝ) (i : ι) : ℝ :=
  if i ∈ R then q^2 else if i ∈ T then q else 1

theorem support_swap (S R T : Finset ι) (a : ι × ι) :
    a.swap ∈ support S R T ↔ a ∈ support S R T := by
  rcases a with ⟨i,j⟩
  simp only [support, mem_union, mem_product, Prod.swap_prod_mk]
  tauto

theorem support_diag {S R T : Finset ι} (hr : R ⊆ S) (i : ι) :
    (i,i) ∈ support S R T ↔ i ∈ S := by
  simp only [support, mem_union, mem_product]
  have h : i ∈ R → i ∈ S := fun hi => hr hi
  tauto

theorem support_size {S R T : Finset ι} (hr : R ⊆ S) (ht : Disjoint S T) :
    (support S R T).card = S.card*S.card + 2*R.card*T.card := by
  have h₁ : Disjoint (S ×ˢ S) (R ×ˢ T) := by
    apply disjoint_left.mpr
    intro a ha hb
    exact disjoint_left.mp ht (mem_product.mp ha).2 (mem_product.mp hb).2
  have h₂ : Disjoint (S ×ˢ S ∪ R ×ˢ T) (T ×ˢ R) := by
    apply disjoint_left.mpr
    intro a ha hb
    apply disjoint_left.mp ht _ (mem_product.mp hb).1
    rcases mem_union.mp ha with h|h
    · exact (mem_product.mp h).1
    · exact hr (mem_product.mp h).1
  rw [support, card_union_of_disjoint h₂, card_union_of_disjoint h₁,
    card_product, card_product, card_product]
  ring

theorem leakage_size {S R T : Finset ι} (hr : R ⊆ S) (ht : Disjoint S T) :
    (leakage S R T).card = S.card*T.card := by
  have h₁ : Disjoint ((S \ R) ×ˢ T) (T ×ˢ R) := by
    apply disjoint_left.mpr
    intro a ha hb
    exact disjoint_left.mp ht (mem_sdiff.mp (mem_product.mp ha).1).1 (mem_product.mp hb).1
  rw [leakage, card_union_of_disjoint h₁, card_product, card_product,
    card_sdiff_of_subset hr, mul_comm T.card, ← add_mul, Nat.sub_add_cancel (card_le_card hr)]

theorem weight_ne (R T : Finset ι) {q : ℝ} (hq : q ≠ 0) (i : ι) : weight R T q i ≠ 0 := by
  unfold weight
  split
  · exact pow_ne_zero _ hq
  · split <;> simp [hq]

def cx (S R T : Finset ι) (q : ℝ) (i : ι) := if i ∈ S then weight R T q i else 0
def exx (S R T : Finset ι) (q : ℝ) (i : ι) :=
  if i ∈ S ∪ T then (weight R T q i)⁻¹ else 0
def err (S R T : Finset ι) (q : ℝ) (a : ι × ι) :=
  cx S R T q a.1 * exx S R T q a.2 - rate (support S R T) (weight R T q) a

theorem err_diag {S R T : Finset ι} (hr : R ⊆ S)
    (q : ℝ) (i : ι) : err S R T q (i,i) = 0 := by
  by_cases h : i ∈ S <;> simp [err, cx, exx, rate, support_diag (T := T) hr, h, div_eq_mul_inv]

theorem err_sq {S R T : Finset ι} (hr : R ⊆ S) (ht : Disjoint S T)
    {q : ℝ} (hq : q ≠ 0) (a : ι × ι) :
    (err S R T q a)^2 = if a ∈ leakage S R T then 1/q^2 else 0 := by
  rcases a with ⟨i,j⟩
  have classif (x : ι) :
      (x ∈ S ∧ x ∈ R ∧ x ∉ T) ∨ (x ∈ S ∧ x ∉ R ∧ x ∉ T) ∨
      (x ∉ S ∧ x ∉ R ∧ x ∈ T) ∨ (x ∉ S ∧ x ∉ R ∧ x ∉ T) := by
    have h : x ∈ R → x ∈ S := fun hx => hr hx
    have h' : x ∈ S → x ∉ T := fun hx => disjoint_left.mp ht hx
    tauto
  rcases classif i with ⟨hi, ri, ti⟩|⟨hi, ri, ti⟩|⟨hi, ri, ti⟩|⟨hi, ri, ti⟩ <;>
    rcases classif j with ⟨hj, rj, tj⟩|⟨hj, rj, tj⟩|⟨hj, rj, tj⟩|⟨hj, rj, tj⟩ <;>
    simp [err, cx, exx, rate, support, leakage, weight, hi, ri, ti, hj, rj, tj,
      div_eq_mul_inv]
  field_simp

theorem corr_plus_cross (S R T : Finset ι) (q : ℝ) :
    corr (support S R T) (weight R T q) + cross (diagonal (cx S R T q)) (diagonal (exx S R T q)) =
      diagonal (mask (support S R T)) + twist (err S R T q) := by
  ext a b
  by_cases hab : a.swap = b <;> simp [corr, twist, diag_cross, err, hab]
  ring

variable [Fintype ι]

theorem err_energy {S R T : Finset ι} (hr : R ⊆ S) (ht : Disjoint S T)
    {q : ℝ} (hq : q ≠ 0) :
    ∑ a, (err S R T q a)^2 = (S.card : ℝ) * T.card / q^2 := by
  simp_rw [err_sq hr ht hq]
  rw [sum_ite_mem, univ_inter, sum_const, leakage_size hr ht]
  simp [div_eq_mul_inv]

end
end ATG.Lower
