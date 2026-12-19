module

public import Maximal.Grid
public import Maximal.Scale

@[expose] public section

noncomputable section
open Finset
namespace Maximal.Lower
open scoped Classical

/-! The equality case of the occupied-cell bound. -/

variable {m : ℕ} {P : Pattern (m*m)}

lemma balanced {f : Fin (m*m) → ℕ} (hr : #(univ.image f) = m)
    (hcap : ∀ a ∈ univ.image f, #(univ.filter fun i => f i = a) ≤ m) :
    ∀ a ∈ univ.image f, #(univ.filter fun i => f i = a) = m := by
  intro a ha
  by_contra h
  have hle : (∑ a ∈ univ.image f, #(univ.filter fun i => f i = a)) <
      ∑ _ ∈ univ.image f, m :=
    sum_lt_sum hcap ⟨a,ha,lt_of_le_of_ne (hcap a ha) h⟩
  rw [sum_card_fiberwise_eq_card_filter] at hle
  simp [hr] at hle

lemma band_separates {f : Fin (m*m) → ℕ} (hm : 0 < m) (hf : Monotone f)
    (hc : ∀ a ∈ univ.image f, #(univ.filter fun i => f i = a) = m)
    {i j : Fin (m*m)} (h : f i < f j) : i.val/m < j.val/m := by
  let A := (univ.image f).filter (· ≤ f i)
  let B := univ.filter (fun x => f x ∈ A)
  have h₁ : B.card = A.card*m := by
    unfold B
    rw [← sum_card_fiberwise_eq_card_filter]
    exact sum_const_nat fun a ha => hc a (mem_filter.mp ha).1
  have h₂ : Iic i ⊆ B := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr
      ⟨mem_image_of_mem _ (mem_univ _),hf (mem_Iic.mp hx)⟩⟩
  have h₃ : B ⊆ Iio j := by
    intro x hx
    exact mem_Iio.mpr (hf.reflect_lt (lt_of_le_of_lt
      (mem_filter.mp (mem_filter.mp hx).2).2 h))
  have bl := card_le_card h₂
  have br := card_le_card h₃
  rw [Fin.card_Iic,h₁] at bl
  rw [Fin.card_Iio,h₁] at br
  exact lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul hm).mpr bl) ((Nat.le_div_iff_mul_le hm).mpr br)

lemma band_same {f : Fin (m*m) → ℕ} (hm : 0 < m) (hf : Monotone f)
    (hc : ∀ a ∈ univ.image f, #(univ.filter fun i => f i = a) = m)
    {i j : Fin (m*m)} (h : i.val/m = j.val/m) : f i = f j := by
  rcases lt_trichotomy (f i) (f j) with hl|he|hg
  · exact ((band_separates hm hf hc hl).ne h).elim
  · exact he
  · exact ((band_separates hm hf hc hg).ne h.symm).elim

lemma balanced_pair {f g : Fin (m*m) → ℕ} (hr : #(univ.image f) = m)
    (hs : #(univ.image g) = m)
    (hi : Function.Injective fun i => (f i,g (P i))) :
    ∀ a ∈ univ.image f, #(univ.filter fun i => f i = a) = m := by
  apply balanced hr
  intro a _
  refine le_trans ?_ hs.le
  apply card_le_card_of_injOn (fun i => g (P i))
  · exact fun i _ => mem_image_of_mem _ (mem_univ _)
  intro i hi' j hj' e
  exact hi (Prod.ext ((mem_filter.mp hi').2.trans (mem_filter.mp hj').2.symm) e)

theorem full_of_density (hm : 0 < m) (hd : 2*density P = m) : Grid.Full P := by
  obtain ⟨f,g,hf,hg,hfg⟩ := density_attained P
  have rpos : 0 < #(univ.image f) := by
    let i : Fin (m*m) := ⟨0,by positivity⟩
    exact card_pos.mpr ⟨_,mem_image_of_mem f (mem_univ i)⟩
  let S := univ.image f ×ˢ univ.image g
  let cellOf := fun i => (f i, g (P i))
  let t := fun z => #(univ.filter fun i => cellOf i = z)
  have hmem (i) : cellOf i ∈ S :=
    mem_product.mpr ⟨mem_image_of_mem _ (mem_univ _),mem_image_of_mem _ (mem_univ _)⟩
  have ht : ∑ z ∈ S, (t z:ℝ) = (m:ℝ)^2 := by
    unfold t
    rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter, filter_true_of_mem (fun i _ => hmem i)]
    simp [sq]
  have occ : S.filter (fun z => 0 < t z) = cells P f g := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi⟩ := card_pos.mp (mem_filter.mp hz).2
      exact mem_image.mpr ⟨i,mem_univ _,(mem_filter.mp hi).2⟩
    · intro hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact mem_filter.mpr ⟨hmem i,card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩⟩
  rw [hfg,ratio,← mul_div_assoc,div_eq_iff (by positivity)] at hd
  obtain ⟨hr',hc',ht'⟩ := scale_equality t rpos (Nat.cast_pos.mpr hm)
    (show S.card = #(univ.image f) * #(univ.image g) from card_product _ _) ht (by rwa [occ])
  have hr : #(univ.image f) = m := by exact_mod_cast hr'
  have hc : #(univ.image g) = m := by exact_mod_cast hc'
  have he : #(cells P f g) = m*m := by
    rw [← occ, filter_true_of_mem fun z hz => by rw [ht' z hz]; norm_num]
    exact (card_product _ _).trans (by rw [hr,hc])
  have hi : Function.Injective fun i => (f i,g (P i)) := by
    intro i j e
    have hx : #(cells P f g) = #(univ : Finset (Fin (m*m))) := by simp [he]
    exact injOn_of_card_image_eq hx (mem_univ _) (mem_univ _) e
  have hi' : Function.Injective fun j => (g j,f (P.symm j)) := by
    intro i j e
    apply P.symm.injective
    apply hi
    simpa using congrArg Prod.swap e
  intro i j e
  exact hi (Prod.ext (band_same hm hf (balanced_pair hr hc hi) (Prod.mk.inj e).1)
    (band_same hm hg (balanced_pair hc hr hi') (Prod.mk.inj e).2))

theorem full_iff_density (hm : 0 < m) : Grid.Full P ↔ 2*density P = m :=
  ⟨Grid.full_density hm,full_of_density hm⟩

end Maximal.Lower
