module

public import Maximal.WindowDefs

@[expose] public section

noncomputable section
open Finset
namespace Maximal.Window

variable {u b d : ℕ}
abbrev Axis (u : ℕ) := Finset (Fin u)

def point (b : ℕ) (I : Axis u) (i : Fin b) (x : Fin (I.card/b)) : Fin u :=
  I.orderEmbOfFin rfl ⟨i.val * (I.card/b) + x.val, by
    calc
      _ < i.val * (I.card/b) + I.card/b := Nat.add_lt_add_left x.isLt _
      _ = (i.val+1) * (I.card/b) := (Nat.succ_mul _ _).symm
      _ ≤ b * (I.card/b) := Nat.mul_le_mul_right _ i.isLt
      _ ≤ I.card := Nat.mul_div_le _ _⟩

def cut (b : ℕ) (I : Axis u) (i : Fin b) : Axis u :=
  univ.image (point b I i)

theorem cut_card (I : Axis u) (i : Fin b) : (cut b I i).card = I.card/b := by
  have inj : Function.Injective (point b I i) := by
    intros x y h
    have h' := (I.orderEmbOfFin rfl).injective h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h'))
  rw [cut, card_image_of_injective _ inj, card_univ, Fintype.card_fin]

theorem cut_subset (I : Axis u) (i : Fin b) : cut b I i ⊆ I := by
  intro x hx
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  exact I.orderEmbOfFin_mem rfl _

theorem cut_lt (I : Axis u) {i j : Fin b} (h : i < j) :
    ∀ x ∈ cut b I i, ∀ y ∈ cut b I j, x < y := by
  intro x hx y hy
  obtain ⟨p,_,rfl⟩ := mem_image.mp hx
  obtain ⟨q,_,rfl⟩ := mem_image.mp hy
  apply (I.orderEmbOfFin rfl).strictMono
  change i.val * (I.card/b) + p.val < j.val * (I.card/b) + q.val
  calc
    _ < i.val * (I.card/b) + I.card/b := Nat.add_lt_add_left p.isLt _
    _ = (i.val+1) * (I.card/b) := (Nat.succ_mul _ _).symm
    _ ≤ j.val * (I.card/b) := Nat.mul_le_mul_right _ h
    _ ≤ _ := Nat.le_add_right _ _

theorem cut_children {I : Axis u} (hb : 0 < b) (hi : I.Nonempty)
    (hd : b^(d+1) ∣ I.card) : Children d I (cut b I) := by
  refine ⟨fun i => ⟨?_, cut_subset I i, ?_⟩, fun _ _ h => cut_lt I h⟩
  · rw [← card_pos, cut_card]
    have dvd : b ∣ I.card := dvd_trans (by rw [pow_succ]; exact dvd_mul_left _ _) hd
    exact Nat.div_pos (Nat.le_of_dvd (card_pos.mpr hi) dvd) hb
  · rw [cut_card]
    obtain ⟨a,ha⟩ := hd
    exact ⟨a, by rw [ha, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hb]⟩

theorem cut_sum {I : Axis u} (hi : b ∣ I.card) (f : Fin u → ℝ) :
    ∑ i : Fin b, ∑ x ∈ cut b I i, f x = ∑ x ∈ I, f x := by
  have pair : (↑(univ : Finset (Fin b)) : Set (Fin b)).PairwiseDisjoint (cut b I) := by
    intro i _ j _ h
    apply disjoint_left.mpr
    intro x hx hy
    rcases lt_or_gt_of_ne h with h'|h'
    · exact (lt_irrefl x) (cut_lt I h' x hx x hy)
    · exact (lt_irrefl x) (cut_lt I h' x hy x hx)
  have join : univ.biUnion (cut b I) = I := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,_,hix⟩ := mem_biUnion.mp hx
      exact cut_subset _ _ hix
    rw [card_biUnion pair]
    simp [cut_card, Nat.mul_div_cancel' hi]
  rw [← sum_biUnion pair, join]

def mean (b : ℕ) (f : Fin b → ℝ) : ℝ := (∑ i, f i) / b

theorem density_range (A : Board u) {η : ℝ} (he : η < 1) (I J : Axis u) :
    η ≤ density A η I J ∧ density A η I J ≤ 2 := by
  unfold density
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  have hc : ((I ×ˢ J \ A).card : ℝ) ≤ (I.card : ℝ)*J.card := by
    rw [← Nat.cast_mul, ← card_product]
    exact_mod_cast card_le_card sdiff_subset
  have h : (((I ×ˢ J \ A).card : ℝ) / ((I.card : ℝ)*J.card)) ≤ 1 :=
    div_le_one_of_le₀ hc (by positivity)
  linarith

private theorem density_eq (A : Board u) (η : ℝ) (I J : Axis u) :
    density A η I J = η +
       (∑ x ∈ I, ∑ y ∈ J, if (x,y) ∉ A then (1:ℝ) else 0) / ((I.card : ℝ)*J.card) := by
  unfold density
  rw [← sum_product I J (fun p => if p ∉ A then (1:ℝ) else 0), sum_boole]
  have : {p ∈ I ×ˢ J | p ∉ A} = I ×ˢ J \ A := by ext; simp
  rw [this]

private theorem cut_avg (hb : 0 < b) {I : Axis u} (hi : b ∣ I.card)
    (η t : ℝ) (f : Fin u → ℝ) :
    mean b (fun i => η + (∑ x ∈ cut b I i, f x) / (((cut b I i).card : ℝ)*t))
      = η + (∑ x ∈ I, f x) / ((I.card : ℝ)*t) := by
  have hb' : (b : ℝ) ≠ 0 := by positivity
  have h : ((I.card / b : ℕ) : ℝ) * b = I.card := by exact_mod_cast Nat.div_mul_cancel hi
  simp only [mean, cut_card, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← sum_div, cut_sum hi, add_div]
  rw [mul_div_cancel_left₀ _ hb']
  have denom : (((I.card / b : ℕ) : ℝ) * t) * b = (I.card : ℝ)*t := by
    rw [mul_right_comm, h]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← denom]
  simp only [mul_inv, mul_assoc]

theorem cut_row (hb : 0 < b) {I : Axis u} (hi : b ∣ I.card)
    (A : Board u) (η : ℝ) (J : Axis u) :
    mean b (fun i => density A η (cut b I i) J) = density A η I J := by
  simp only [density_eq]
  exact cut_avg hb hi η J.card _

theorem cut_col (hb : 0 < b) {J : Axis u} (hj : b ∣ J.card)
    (A : Board u) (η : ℝ) (I : Axis u) :
    mean b (fun j => density A η I (cut b J j)) = density A η I J := by
  have rev (K : Axis u) : density A η I K = η +
       (∑ y ∈ K, ∑ x ∈ I, if (x,y) ∉ A then (1:ℝ) else 0) / ((K.card : ℝ)*I.card) := by
    rw [density_eq, sum_comm, mul_comm]
  simp only [rev]
  exact cut_avg hb hj η I.card _

end Maximal.Window
