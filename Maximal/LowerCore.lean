module

public import Maximal.Basic

@[expose] public section

noncomputable section
open Finset
namespace Maximal.Lower
open scoped Classical

abbrev Grid := Finset (ℕ × ℕ)
def rows (S : Grid) := S.image Prod.fst
def cols (S : Grid) := S.image Prod.snd

def Core (S : Grid) (d : ℕ) : Prop :=
  S.Nonempty ∧
  (∀ a ∈ rows S, d ≤ #(S.filter (fun e => e.1 = a))) ∧
  (∀ b ∈ cols S, d ≤ #(S.filter (fun e => e.2 = b)))

lemma core_exists (S : Grid) (d : ℕ) (h : d * (#(rows S) + #(cols S)) < S.card) :
    ∃ T ⊆ S, Core T d := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hr : ∀ a ∈ rows S, d ≤ #(S.filter (fun e => e.1 = a))
    · by_cases hc : ∀ b ∈ cols S, d ≤ #(S.filter (fun e => e.2 = b))
      · exact ⟨S, Subset.rfl, card_pos.mp (by omega),hr,hc⟩
      push Not at hc
      obtain ⟨b,hb,hb'⟩ := hc
      let T := S.filter fun e => e.2 ≠ b
      have ht : T ⊆ S := filter_subset _ _
      have hr' : #(rows T) ≤ #(rows S) := card_le_card (image_mono Prod.fst ht)
      have hc' : cols T ⊆ (cols S).erase b := by
        intro x hx
        obtain ⟨e,he,rfl⟩ := mem_image.mp hx
        exact mem_erase.mpr ⟨(mem_filter.mp he).2,mem_image_of_mem _ (ht he)⟩
      have h' := card_le_card hc'
      rw [card_erase_of_mem hb] at h'
      have hb0 := card_pos.mpr (show (cols S).Nonempty from ⟨b,hb⟩)
      have h'' := Nat.mul_le_mul_left d (show #(rows T)+#(cols T)+1 ≤ #(rows S)+#(cols S) by omega)
      rw [Nat.mul_add, Nat.mul_one] at h''
      have hsize : #(S.filter (fun e => e.2 = b)) + #T = #S := card_filter_add_card_filter_not _
      have hs : T ⊂ S := ssubset_iff_of_subset ht |>.mpr (by
        obtain ⟨e,he,eb⟩ := mem_image.mp hb
        exact ⟨e,he,fun he' => (mem_filter.mp he').2 eb⟩)
      obtain ⟨U,hu,hcore⟩ := ih T hs (by omega)
      exact ⟨U,hu.trans ht,hcore⟩
    push Not at hr
    obtain ⟨a,ha,ha'⟩ := hr
    let T := S.filter fun e => e.1 ≠ a
    have ht : T ⊆ S := filter_subset _ _
    have hc' : #(cols T) ≤ #(cols S) := card_le_card (image_mono Prod.snd ht)
    have hr' : rows T ⊆ (rows S).erase a := by
      intro x hx
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      exact mem_erase.mpr ⟨(mem_filter.mp he).2,mem_image_of_mem _ (ht he)⟩
    have h' := card_le_card hr'
    rw [card_erase_of_mem ha] at h'
    have ha0 := card_pos.mpr (show (rows S).Nonempty from ⟨a,ha⟩)
    have h'' := Nat.mul_le_mul_left d (show #(rows T)+#(cols T)+1 ≤ #(rows S)+#(cols S) by omega)
    rw [Nat.mul_add, Nat.mul_one] at h''
    have hsize : #(S.filter (fun e => e.1 = a)) + #T = #S := card_filter_add_card_filter_not _
    have hs : T ⊂ S := ssubset_iff_of_subset ht |>.mpr (by
      obtain ⟨e,he,ea⟩ := mem_image.mp ha
      exact ⟨e,he,fun he' => (mem_filter.mp he').2 ea⟩)
    obtain ⟨U,hu,hcore⟩ := ih T hs (by omega)
    exact ⟨U,hu.trans ht,hcore⟩

end Maximal.Lower
