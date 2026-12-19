module

public import Maximal.TransferLower

@[expose] public section

/-! Combining two avoiding boards. The first and last rows of the pattern
determine whether the columns of the two boards are interchanged. The same
combination works for the two extremal functions. -/

noncomputable section
open Finset
open scoped Classical
namespace Maximal
namespace Transfer
variable {k m n : ℕ} {P : Pattern k}

abbrev Placement (m n : ℕ) := (Fin m ⊕ Fin n) ≃ Fin (m+n)

/-- Choose a placement with an orientation opposite to that of the
two extreme rows of the pattern. -/
structure Suitable (P : Pattern k) (e : Placement m n) : Prop where
  left : StrictMono (fun i : Fin m => e (.inl i))
  right : StrictMono (fun j : Fin n => e (.inr j))
  ends : ∃ a b : Fin k, (∀ i, a ≤ i) ∧ (∀ i, i ≤ b) ∧
    ∀ (c : Fin k → Fin (m+n)), StrictMono c → ∀ x y,
      c (P a) = e (.inl x) → c (P b) = e (.inr y) → False

lemma placement (hk : 2 ≤ k) (P : Pattern k) (m n : ℕ) :
    ∃ e : Placement m n, Suitable P e := by
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨k-1,by omega⟩
  have h₁ : ∀ i, a ≤ i := fun _ => Nat.zero_le _
  have h₂ : ∀ i, i ≤ b := fun i => show i.val ≤ k-1 by omega
  have hne : a ≠ b := ne_of_lt (show 0 < k-1 by omega : a.val < b.val)
  rcases (P.injective.ne hne).lt_or_gt with h|h
  · let e : Placement m n :=
      ((Equiv.sumComm _ _).trans finSumFinEquiv).trans (finCongr (Nat.add_comm n m))
    refine ⟨e,⟨?_,?_,a,b,h₁,h₂,?_⟩⟩
    · intro i j hij
      change n+i.val < n+j.val
      exact Nat.add_lt_add_left hij _
    · exact fun _ _ h => h
    · intro c hc x y hx hy
      have hh := hc h
      rw [hx,hy] at hh
      change n+x.val < y.val at hh
      omega
  · refine ⟨finSumFinEquiv,⟨fun _ _ h => h,?_,a,b,h₁,h₂,?_⟩⟩
    · intro i j hij
      change m+i.val < m+j.val
      exact Nat.add_lt_add_left hij _
    · intro c hc x y hx hy
      have hh := hc h
      rw [hx,hy] at hh
      change m+y.val < x.val at hh
      omega

def combine (e : Placement m n) (A : Board m) (B : Board n) : Board (m+n) :=
  A.image (fun z => (Fin.castAdd n z.1, e (.inl z.2))) ∪
  B.image (fun z => (Fin.natAdd m z.1, e (.inr z.2)))

lemma combine_card (e : Placement m n) (A : Board m) (B : Board n) :
    (combine e A B).card = A.card + B.card := by
  have hl : Function.Injective (fun z : Fin m × Fin m => (Fin.castAdd n z.1,e (.inl z.2))) := by
    rintro ⟨i,j⟩ ⟨x,y⟩ h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    exact Prod.ext (Fin.ext (congrArg (@Fin.val (m+n)) h1)) (Sum.inl.inj (e.injective h2))
  have hr : Function.Injective (fun z : Fin n × Fin n => (Fin.natAdd m z.1,e (.inr z.2))) := by
    rintro ⟨i,j⟩ ⟨x,y⟩ h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    exact Prod.ext (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h1))) (Sum.inr.inj (e.injective h2))
  unfold combine
  rw [card_union_of_disjoint, card_image_of_injective _ hl, card_image_of_injective _ hr]
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  obtain ⟨j,_,h⟩ := mem_image.mp hz'
  cases e.injective (Prod.mk.inj h).2

lemma pullback {A : Board m} {r c : Fin k → Fin n} (hr : StrictMono r) (hc : StrictMono c)
    {f g : Fin m → Fin n} (hf : StrictMono f) (hg : StrictMono g)
    (h : ∀ i, ∃ z ∈ A, (f z.1,g z.2) = (r i,c (P i))) : Contains A P := by
  choose z hm he using h
  have h1 (i) : f (z i).1 = r i := (Prod.mk.inj (he i)).1
  have h2 (i) : g (z (P.symm i)).2 = c i := by simpa using (Prod.mk.inj (he (P.symm i))).2
  refine ⟨fun i => (z i).1,fun i => (z (P.symm i)).2,?_,?_,?_⟩
  · exact fun i j hij => hf.monotone.reflect_lt (by rw [h1,h1]; exact hr hij)
  · exact fun i j hij => hg.monotone.reflect_lt (by rw [h2,h2]; exact hc hij)
  · intro i
    simpa using hm i

lemma combine_avoid {A : Board m} {B : Board n} {e : Placement m n}
    (he : Suitable P e) (ha : ¬ Contains A P) (hb : ¬ Contains B P) :
    ¬ Contains (combine e A B) P := by
  rintro ⟨r,c,hr,hc,h⟩
  obtain ⟨a,b,ha',hb',hsep⟩ := he.ends
  have hd (i) := mem_union.mp (h i)
  have hl (i) (hi : (r i).val < m) :
      ∃ z ∈ A, (Fin.castAdd n z.1, e (.inl z.2)) = (r i,c (P i)) := by
    rcases hd i with h|h
    · exact mem_image.mp h
    · obtain ⟨z,_,hz⟩ := mem_image.mp h
      have hv : m+z.1.val = (r i).val := congrArg Fin.val (Prod.mk.inj hz).1
      omega
  have hR (i) (hi : m ≤ (r i).val) :
      ∃ z ∈ B, (Fin.natAdd m z.1, e (.inr z.2)) = (r i,c (P i)) := by
    rcases hd i with h|h
    · obtain ⟨z,_,hz⟩ := mem_image.mp h
      have hv : z.1.val = (r i).val := congrArg Fin.val (Prod.mk.inj hz).1
      omega
    · exact mem_image.mp h
  by_cases hleft : (r b).val < m
  · apply ha
    exact pullback hr hc (f := Fin.castAdd n) (fun _ _ h => h) he.left
      (fun i => hl i (lt_of_le_of_lt (hr.monotone (hb' i) : (r i).val ≤ (r b).val) hleft))
  by_cases hright : m ≤ (r a).val
  · apply hb
    exact pullback hr hc (f := Fin.natAdd m) (fun _ _ h => Nat.add_lt_add_left h _) he.right
      (fun i => hR i (le_trans hright (hr.monotone (ha' i) : (r a).val ≤ (r i).val)))
  obtain ⟨x,_,hx⟩ := hl a (lt_of_not_ge hright)
  obtain ⟨y,_,hy⟩ := hR b (le_of_not_gt hleft)
  exact hsep c hc x.2 y.2 (Prod.mk.inj hx).2.symm (Prod.mk.inj hy).2.symm

def joinPerm (e : Placement m n) (z : Pattern m × Pattern n) : Pattern (m+n) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr z.1 z.2)).trans e

@[simp] lemma join_left (e : Placement m n) (x : Pattern m × Pattern n) (i : Fin m) :
    joinPerm e x (Fin.castAdd n i) = e (.inl (x.1 i)) := by simp [joinPerm]

@[simp] lemma join_right (e : Placement m n) (x : Pattern m × Pattern n) (i : Fin n) :
    joinPerm e x (Fin.natAdd m i) = e (.inr (x.2 i)) := by simp [joinPerm]

lemma join_inj (e : Placement m n) : Function.Injective (joinPerm e) := by
  intro x y h
  apply Prod.ext
  · apply Equiv.ext
    intro i
    have he := DFunLike.congr_fun h (Fin.castAdd n i)
    simpa using he
  · apply Equiv.ext
    intro i
    have he := DFunLike.congr_fun h (Fin.natAdd m i)
    simpa using he

lemma join_graph (e : Placement m n) (x : Pattern m × Pattern n) :
    graph (joinPerm e x) ⊆ combine e (graph x.1) (graph x.2) := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  induction i using Fin.addCases with
  | left i =>
    rw [join_left]
    exact mem_union_left _ (mem_image.mpr ⟨(i,x.1 i),mem_image.mpr ⟨i,mem_univ _,rfl⟩,rfl⟩)
  | right j =>
    rw [join_right]
    exact mem_union_right _ (mem_image.mpr ⟨(j,x.2 j),mem_image.mpr ⟨j,mem_univ _,rfl⟩,rfl⟩)
end Transfer

open Transfer
variable {k n : ℕ} {P : Pattern k}

@[simp] lemma mem_avoid {Q : Pattern n} : Q ∈ avoid P n ↔ ¬ Contains (graph Q) P := by
  simp [avoid]

theorem avoid_mul (hk : 2 ≤ k) (P : Pattern k) (m n : ℕ) :
    (avoid P m).card * (avoid P n).card ≤ (avoid P (m+n)).card := by
  obtain ⟨e,he⟩ := placement hk P m n
  rw [← card_product]
  apply card_le_card_of_injOn (joinPerm e) _ (join_inj e).injOn
  intro x hx
  obtain ⟨ha,hb⟩ := mem_product.mp hx
  apply mem_avoid.mpr
  rintro ⟨r,c,hr,hc,hm⟩
  exact combine_avoid he (mem_avoid.mp ha) (mem_avoid.mp hb)
    ⟨r,c,hr,hc,fun i => join_graph e x (hm i)⟩

def extremal (P : Pattern k) (n : ℕ) : ℕ :=
  (univ.filter (fun A : Board n => ¬ Contains A P)).sup card

lemma le_extremal {A : Board n} (ha : ¬ Contains A P) : A.card ≤ extremal P n :=
  Finset.le_sup (f := card) (mem_filter.mpr ⟨mem_univ _,ha⟩)

lemma extremal_witness (hk : 2 ≤ k) (P : Pattern k) (n : ℕ) :
    ∃ A : Board n, ¬ Contains A P ∧ A.card = extremal P n := by
  let S := univ.filter (fun A : Board n => ¬ Contains A P)
  have h : S.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rintro ⟨_,_,_,_,hm⟩
    exact notMem_empty _ (hm ⟨0,by omega⟩)
  obtain ⟨A,ha,hc⟩ := Finset.sup_mem_of_nonempty (f := card) h
  exact ⟨A,(mem_filter.mp ha).2,hc⟩

theorem extremal_add (hk : 2 ≤ k) (P : Pattern k) (m n : ℕ) :
    extremal P m + extremal P n ≤ extremal P (m+n) := by
  obtain ⟨A,ha,hA⟩ := extremal_witness hk P m
  obtain ⟨B,hb,hB⟩ := extremal_witness hk P n
  obtain ⟨e,he⟩ := placement hk P m n
  rw [← hA,← hB,← combine_card e]
  exact le_extremal (combine_avoid he ha hb)

lemma avoids_smaller (hn : n < k) (P : Pattern k) (A : Board n) :
    ¬ Contains A P := by
  rintro ⟨r,_,hr,_,_⟩
  have hc := Fintype.card_le_of_injective _ hr.injective
  simp only [Fintype.card_fin] at hc
  omega

lemma avoid_pos (hk : 2 ≤ k) (P : Pattern k) (n : ℕ) : 0 < (avoid P n).card := by
  have hb (m : ℕ) (hm : m < k) : 0 < (avoid P m).card :=
    card_pos.mpr ⟨Equiv.refl _,mem_avoid.mpr (avoids_smaller hm _ _)⟩
  induction n with
  | zero => exact hb 0 (by omega)
  | succ n ih => exact lt_of_lt_of_le (Nat.mul_pos ih (hb 1 (by omega))) (avoid_mul hk P n 1)

theorem FH_one (hk : 2 ≤ k) (P : Pattern k) : 1 ≤ FH P := by
  simpa using FH_ge_card hk (avoids_smaller (show 1 < k by omega) P univ)

theorem SW_one (hk : 2 ≤ k) (P : Pattern k) : 1 ≤ SW P := by
  have hh : 1 ≤ (avoid P 1).card := avoid_pos hk P 1
  have he : ((avoid P 1).card:ℝ) ≤ SW P := by simpa using SW_ge_count (P:=P) hk (show 0 < 1 by decide)
  exact le_trans (by exact_mod_cast hh) he
end Maximal
