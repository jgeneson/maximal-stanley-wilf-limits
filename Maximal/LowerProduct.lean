module

public import Maximal.Basic

@[expose] public section

noncomputable section
open Finset
namespace Maximal.Lower
open scoped Classical

/-! Independent Bernoulli choices on any finite set, with cylinder events. -/

variable {α : Type*} [DecidableEq α]

def wt (s : Finset α) (p : ℝ) (X : Finset α) :=
  (∏ _ ∈ X, p) * ∏ _ ∈ s \ X, (1-p)

lemma wt_nn (s : Finset α) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (X : Finset α) :
    0 ≤ wt s p X :=
  mul_nonneg (prod_nonneg fun _ _ => hp.1) (prod_nonneg fun _ _ => sub_nonneg.mpr hp.2)

lemma wt_sum (s : Finset α) (p : ℝ) : ∑ X ∈ s.powerset, wt s p X = 1 := by
  unfold wt
  rw [← prod_add (fun _ => p) (fun _ => 1-p)]
  simp

def agrees (a b X : Finset α) : Prop := a ⊆ X ∧ Disjoint b X

lemma wt_event {s a b : Finset α} (ha : a ⊆ s) (hb : b ⊆ s) (hd : Disjoint a b)
    (p : ℝ) :
    (∑ X ∈ s.powerset, if agrees a b X then wt s p X else 0) =
    p ^ a.card * (1-p) ^ b.card := by
  let f := fun i => if i ∈ b then (0 : ℝ) else p
  let g := fun i => if i ∈ a then (0 : ℝ) else 1-p
  have step : ∀ i ∈ s, f i + g i =
      (if i ∈ a then p else 1) * (if i ∈ b then 1-p else 1) := by
    intro i _
    by_cases h : i ∈ a
    · simp [f, g, h, disjoint_left.mp hd h]
    · by_cases e : i ∈ b <;> simp [f, g, h, e]
  have eq : (∏ i ∈ s, (f i + g i)) = p^a.card * (1-p)^b.card := by
    rw [prod_congr rfl step, prod_mul_distrib, prod_ite_mem, prod_ite_mem,
      inter_eq_right.mpr ha, inter_eq_right.mpr hb, prod_const, prod_const]
  rw [← eq, prod_add]
  apply sum_congr rfl
  intro X _
  by_cases hap : a ⊆ X
  · by_cases hbp : Disjoint b X
    · rw [ite_eq_left (show agrees a b X from ⟨hap,hbp⟩)]
      unfold wt
      congr 1
      · exact prod_congr rfl fun i hi => (ite_eq_right (disjoint_right.mp hbp hi)).symm
      · exact prod_congr rfl fun i hi => (ite_eq_right fun e => (mem_sdiff.mp hi).2 (hap e)).symm
    · obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp hbp
      rw [ite_eq_right (show ¬agrees a b X from fun e => hbp e.2),
        prod_eq_zero hi' (show f i = 0 from ite_eq_left hi),zero_mul]
  · obtain ⟨i,hi,hi'⟩ := not_subset.mp hap
    rw [ite_eq_right (show ¬agrees a b X from fun e => hap e.1),
      prod_eq_zero (mem_sdiff.mpr ⟨ha hi,hi'⟩) (show g i = 0 from ite_eq_left hi),mul_zero]

lemma wt_pres {s a : Finset α} (ha : a ⊆ s) (p : ℝ) :
    (∑ X ∈ s.powerset, if a ⊆ X then wt s p X else 0) = p ^ a.card := by
  simpa [agrees] using wt_event ha (empty_subset s) (disjoint_empty_right a) p

end Maximal.Lower
