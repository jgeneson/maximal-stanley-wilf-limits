module

public import Maximal.Grid

@[expose] public section

noncomputable section
open Finset
namespace Maximal.Bands
open Grid
variable {m : ℕ}

abbrev Pos (m : ℕ) := Fin ((2*m)*(2*m))
abbrev Strip (m : ℕ) := Fin m → Fin (2*m)
abbrev Slot (m : ℕ) := Fin m × Fin m × Fin m

def shift (i z : Fin m) : Fin (2*m) := ⟨i.val + z.val, by omega⟩

def place (F : Strip m) (f : Fin m → Fin m) (x : Fin (m*m)) : Pos m :=
  pair (F (hi x)) (shift (lo x) (f (hi x)))

private lemma before {x y : Fin m} (h : x < y) (i j : Fin m) :
    pair x i < pair y j := by
  change i.val + m*x.val < j.val + m*y.val
  have hlt : x.val+1 ≤ y.val := h
  have := Nat.mul_le_mul_left m hlt
  rw [Nat.mul_succ] at this
  omega

theorem place_order {F : Strip m} (hf : StrictMono F) (f : Fin m → Fin m) :
    StrictMono (place F f) := by
  intro x y h
  rcases lt_trichotomy (hi x) (hi y) with hxy|hxy|hyx
  · exact before (hf hxy) _ _
  · have h' : pair (hi x) (lo x) < pair (hi y) (lo y) := by simpa using h
    rw [hxy] at h'
    change (lo x).val + m*(hi y).val < (lo y).val + m*(hi y).val at h'
    unfold place
    rw [hxy]
    change (lo x).val + (f (hi y)).val + 2*m*(F (hi y)).val <
      (lo y).val + (f (hi y)).val + 2*m*(F (hi y)).val
    omega
  · have := before hyx (lo y) (lo x)
    rw [pair_hi_lo, pair_hi_lo] at this
    exact False.elim (h.not_gt this)

def cell (F G : Strip m) (z : Families m) (i j x y : Fin m) : Pos m × Pos m :=
  (pair (F i) (shift ((z.1 i).symm j) x), pair (G j) (shift (z.2 j i) y))

theorem cell_inj {F G : Strip m} (hf : StrictMono F) (hg : StrictMono G) (z : Families m)
    {i j x y i' j' x' y' : Fin m}
    (h : cell F G z i j x y = cell F G z i' j' x' y') :
    i = i' ∧ j = j' ∧ x = x' ∧ y = y' := by
  have hi : i = i' := hf.injective (by simpa [cell] using congrArg (fun t => Grid.hi t.1) h)
  have hj : j = j' := hg.injective (by simpa [cell] using congrArg (fun t => Grid.hi t.2) h)
  subst i' j'
  have lx := congrArg (fun t => (Grid.lo t.1).val) h
  have ly := congrArg (fun t => (Grid.lo t.2).val) h
  simp only [cell, lo_pair, shift] at lx ly
  exact ⟨rfl,rfl,Fin.ext (Nat.add_left_cancel lx),Fin.ext (Nat.add_left_cancel ly)⟩

theorem cost_bound {U : Type} [DecidableEq U] (Z : Finset U) (label : U → Fin (2*m))
    (l : Fin (2*m)) (h : ((Z.filter fun a => label a = l).card:ℝ) ≤ (m:ℝ)^2/8)
    (v : Slot m → U) (hv : Function.Injective v) (hl : ∀ a, label (v a) = l) :
    (∑ i, ∑ x, ∑ y, if v (i,x,y) ∈ Z then (1:ℝ) else 0) ≤ (m:ℝ)^2/8 := by
  let S := (univ : Finset (Slot m)).filter fun t => v t ∈ Z
  have hs : S.image v ⊆ Z.filter (fun a => label a = l) := by
    intro a ha
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨(mem_filter.mp ht).2, hl t⟩
  have hcard := card_le_card hs
  rw [card_image_of_injective _ hv] at hcard
  have e : (∑ i, ∑ x, ∑ y, if v (i,x,y) ∈ Z then (1:ℝ) else 0) = (S.card:ℝ) := by
    unfold S
    rw [← sum_boole]
    simp only [Slot, Fintype.sum_prod_type]
  rw [e]
  exact le_trans (by exact_mod_cast hcard) h
end Maximal.Bands
