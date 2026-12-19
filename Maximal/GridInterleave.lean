module

public import Maximal.Grid

@[expose] public section

/-! Interleaving with an identity permutation. We use indices from zero,
so the odd positions of a one-based permutation have second coordinate 0. -/
noncomputable section
open Finset
namespace Maximal.Grid
variable {n m : ℕ}

def slot (r : Fin 2) (i : Fin n) := finProdFinEquiv (i,r)

lemma slot_val (r : Fin 2) (i : Fin n) : (slot r i).val = r.val + 2*i.val := rfl

lemma slot_mono (r : Fin 2) : StrictMono (slot (n:=n) r) := by
  intro i j hij
  rw [Fin.lt_def,slot_val,slot_val]
  omega

lemma slot_div (s : ℕ) (r : Fin 2) (i : Fin n) : (slot r i).val / (2*s) = i.val / s := by
  rw [← Nat.div_div_eq_div_mul,slot_val]
  have he : (r.val + 2*i.val) / 2 = i.val := by omega
  rw [he]

def FixesOdd (P : Pattern (n*2)) := ∀ i, P (slot 0 i) = slot 0 i

theorem first_cell {P : Pattern (n*2)} (h : FixesOdd P) {s : ℕ} (hs : s ≤ n*2) :
    (s+1)/2 ≤ (cell P s 0 0).card := by
  have hl : (s+1)/2 ≤ n := by omega
  let a : Fin ((s+1)/2) → Fin n := fun i => Fin.castLE hl i
  have ha : StrictMono a := fun _ _ h => h
  have hm : Set.MapsTo (slot 0 ∘ a) ↑(univ : Finset (Fin ((s+1)/2))) ↑(cell P s 0 0) := by
    intro i _
    have hi : (slot 0 (a i)).val < s := by
      change 0 + 2*i.val < s
      omega
    apply mem_filter.mpr
    simp [h _,Nat.div_eq_of_lt hi]
  simpa using card_le_card_of_injOn _ hm ((slot_mono 0).comp ha).injective.injOn

def onSlots (Q : Pattern n) : Equiv.Perm (Fin n × Fin 2) where
  toFun z := (if z.2 = 0 then z.1 else Q z.1,z.2)
  invFun z := (if z.2 = 0 then z.1 else Q.symm z.1,z.2)
  left_inv z := by
    rcases z with ⟨x,r⟩
    by_cases h : r = 0 <;> simp [h]
  right_inv z := by
    rcases z with ⟨x,r⟩
    by_cases h : r = 0 <;> simp [h]

def interleave (Q : Pattern n) : Pattern (n*2) :=
  (finProdFinEquiv.symm.trans (onSlots Q)).trans finProdFinEquiv

@[simp] theorem interleave_left (Q : Pattern n) (i : Fin n) :
    interleave Q (slot 0 i) = slot 0 i := by simp [interleave,onSlots,slot]

@[simp] theorem interleave_right (Q : Pattern n) (i : Fin n) :
    interleave Q (slot 1 i) = slot 1 (Q i) := by simp [interleave,onSlots,slot]

theorem interleave_fixed (Q : Pattern n) : FixesOdd (interleave Q) := interleave_left Q

theorem interleave_contains (Q : Pattern n) : Contains (graph (interleave Q)) Q :=
  ⟨slot 1,slot 1,slot_mono _,slot_mono _,fun i =>
    mem_image.mpr ⟨slot 1 i,mem_univ _,by simp⟩⟩

lemma interleave_cell (Q : Pattern n) (s i j : ℕ) :
    (cell (interleave Q) (2*s) i j).card =
      (cell (Equiv.refl _) s i j (n:=n)).card + (cell Q s i j).card := by
  unfold cell
  simp only [card_filter]
  rw [← Equiv.sum_comp (finProdFinEquiv (m:=n) (n:=2)), Fintype.sum_prod_type]
  have hs (x : Fin n) (r : Fin 2) : finProdFinEquiv (x,r) = slot r x := rfl
  simp only [Fin.sum_univ_two, hs, interleave_left, interleave_right,
    slot_div, Equiv.refl_apply, sum_add_distrib]
  rfl

lemma identity_cell (i j : Fin m) :
    (cell (Equiv.refl _) m i.val j.val (n:=m*m)).card = if i = j then m else 0 := by
  by_cases he : i = j
  · subst j
    have hs : cell (Equiv.refl _) m i.val i.val (n:=m*m) = univ.image (pair i) := by
      ext x
      constructor
      · intro hx
        have hi' : hi x = i := Fin.ext (mem_filter.mp hx).2.1
        exact mem_image.mpr ⟨lo x,mem_univ _,by rw [← hi',pair_hi_lo]⟩
      · intro hx
        obtain ⟨y,_,rfl⟩ := mem_image.mp hx
        apply mem_filter.mpr
        simp [← hi_val]
    have hinj : Function.Injective (pair i) := fun a b h => by simpa using congrArg lo h
    rw [hs,card_image_of_injective _ hinj]
    simp
  · have hv : i.val ≠ j.val := fun h => he (Fin.ext h)
    simp only [he,↓reduceIte,card_eq_zero,eq_empty_iff_forall_notMem]
    intro x hx
    have heq := (mem_filter.mp hx).2
    exact hv (heq.1.symm.trans heq.2)

theorem interleave_full_cell {P : Pattern (m*m)} (hp : Full P) (i j : Fin m) :
    (cell (interleave P) (2*m) i.val j.val).card = 1 + if i = j then m else 0 := by
  rw [interleave_cell,identity_cell,cell_eq hp,add_comm]

theorem interleave_max (hm : 0 < m) {P : Pattern (m*m)} (hp : Full P) :
    IsGreatest (Set.range (fun z : Fin m × Fin m =>
      (cell (interleave P) (2*m) z.1.val z.2.val).card)) (m+1) := by
  constructor
  · let i : Fin m := ⟨0,hm⟩
    refine ⟨(i,i),?_⟩
    change (cell (interleave P) (2*m) i.val i.val).card = m+1
    rw [interleave_full_cell hp,ite_eq_left rfl,add_comm]
  · rintro _ ⟨⟨i,j⟩,rfl⟩
    change (cell (interleave P) (2*m) i.val j.val).card ≤ m+1
    rw [interleave_full_cell hp]
    split <;> omega

private lemma sqrt_sum (i : Fin m) :
    (∑ j : Fin m, Real.sqrt ((1 + if i = j then m else 0 : ℕ) : ℝ)) =
       (m:ℝ) - 1 + Real.sqrt (m + 1) := by
  have hs (j : Fin m) : Real.sqrt ((1 + if i = j then m else 0 : ℕ) : ℝ) =
      1 + if i = j then Real.sqrt (m+1) - 1 else 0 := by
    by_cases h : i = j
    · simp [h,add_comm]
    · simp [h]
  simp only [hs,sum_add_distrib]
  simp
  ring

theorem interleave_sums {P : Pattern (m*m)} (hp : Full P) (i : Fin m) :
    (∑ j : Fin m, Real.sqrt ((cell (interleave P) (2*m) i.val j.val).card : ℝ)) =
      (m:ℝ) - 1 + Real.sqrt (m + 1) ∧
    (∑ j : Fin m, Real.sqrt ((cell (interleave P) (2*m) j.val i.val).card : ℝ)) =
      (m:ℝ) - 1 + Real.sqrt (m + 1) := by
  simp only [interleave_full_cell hp]
  exact ⟨sqrt_sum i, by simpa only [eq_comm] using sqrt_sum i⟩

open Lower in
theorem interleave_density (hm : 0 < m) {P : Pattern (m*m)} (hp : Full P) :
    (m:ℝ) ≤ 2*density (interleave P) := by
  let f (x : Fin (m*m*2)) := x.val / (2*m)
  have hf : Monotone f := fun _ _ h => Nat.div_le_div_right h
  have hrow : univ.image f = range m := by
    ext i
    constructor
    · intro hi'
      obtain ⟨x,_,rfl⟩ := mem_image.mp hi'
      apply mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2*m)).mpr
      convert x.isLt using 1
      ring
    · intro hi'
      let x : Fin m := ⟨i,mem_range.mp hi'⟩
      refine mem_image.mpr ⟨slot 0 (pair x x),mem_univ _,?_⟩
      unfold f
      rw [slot_div]
      exact congrArg Fin.val (hi_pair x x)
  have hsub : range m ×ˢ range m ⊆ cells (interleave P) f f := by
    rintro ⟨i,j⟩ hz
    obtain ⟨hi',hj'⟩ := mem_product.mp hz
    have hpos : 0 < (cell (interleave P) (2*m) i j).card := by
      rw [interleave_full_cell hp (⟨i,mem_range.mp hi'⟩ : Fin m) (⟨j,mem_range.mp hj'⟩ : Fin m)]
      omega
    obtain ⟨x,hx⟩ := card_pos.mp hpos
    obtain ⟨hx₁,hx₂⟩ := (mem_filter.mp hx).2
    exact mem_image.mpr ⟨x,mem_univ _,Prod.ext hx₁ hx₂⟩
  have hc := card_le_card hsub
  rw [card_product,card_range] at hc
  have hc' : (m:ℝ)*m ≤ (cells (interleave P) f f).card := by exact_mod_cast hc
  have hr : (m:ℝ)/2 ≤ ratio (interleave P) f f := by
    rw [ratio,hrow,card_range,le_div_iff₀ (by positivity)]
    linarith
  linarith [hr.trans (ratio_le_density hf hf)]

end Maximal.Grid
