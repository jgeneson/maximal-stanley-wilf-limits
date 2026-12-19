module

public import Maximal.Basic

@[expose] public section

/-! The corner identification inequality and a family of independent blocks. -/
noncomputable section
open Finset
namespace Maximal.Corner
open scoped Classical

variable {m n k r s q : ℕ} {C D : ℝ}

def join (P : Pattern m) (Q : Pattern n) : Pattern (m+n) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr P Q)).trans finSumFinEquiv

@[simp] lemma join_left (P : Pattern m) (Q : Pattern n) (i : Fin m) :
    join P Q (Fin.castAdd n i) = Fin.castAdd n (P i) := by
  simp [join]

@[simp] lemma join_right (P : Pattern m) (Q : Pattern n) (i : Fin n) :
    join P Q (Fin.natAdd m i) = Fin.natAdd m (Q i) := by
  simp [join]

theorem join_inj {P P' : Pattern m} {Q Q' : Pattern n} (h : join P Q = join P' Q') :
    P = P' ∧ Q = Q' := by
  constructor
  · ext i
    have hi := congrArg (fun W : Pattern (m+n) => (W (Fin.castAdd n i)).val) h
    simpa using hi
  · ext i
    have hi := congrArg (fun W : Pattern (m+n) => (W (Fin.natAdd m i)).val) h
    simpa using hi

def First (P : Pattern m) := ∀ i : Fin m, i.val = 0 → P i = i

lemma first_id (m : ℕ) : First (Equiv.refl (Fin m)) := fun _ _ => rfl

lemma first_join {P : Pattern m} (hp : First P) (hm : 0 < m) (Q : Pattern n) :
    First (join P Q) := by
  intro i
  induction i using Fin.addCases with
  | left x =>
    intro hx
    rw [join_left, hp x hx]
  | right y =>
    simp only [Fin.val_natAdd]
    omega

def Bound (P : Pattern m) (C : ℝ) :=
  ∀ a (A : Board a), ¬ Contains A P → (A.card : ℝ) ≤ C*a

private lemma strict_append {f : Fin m → Fin k} {g : Fin n → Fin k}
    (hf : StrictMono f) (hg : StrictMono g)
    (h : ∀ i j, f i < g j) : StrictMono (Fin.append f g) := by
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [Fin.append_left, Fin.append_right, Fin.lt_def,
      Fin.val_castAdd, Fin.val_natAdd] <;> intro hij
  · exact hf hij
  · exact h _ _
  · omega
  · exact hg (Nat.lt_of_add_lt_add_left hij)

private def ready (A : Board k) (P : Pattern m) (z : Fin k × Fin k) : Prop :=
  ∃ r c : Fin m → Fin k, StrictMono r ∧ StrictMono c ∧
    (∀ i, (r i, c (P i)) ∈ A) ∧ (∀ i, r i < z.1) ∧ (∀ i, c i < z.2)

private theorem red_avoids (A : Board k) (P : Pattern m) :
    ¬ Contains (A \ A.filter (ready A P)) (join P (Equiv.refl (Fin 1))) := by
  rintro ⟨f,g,hf,hg,h⟩
  let x := Fin.natAdd m (0 : Fin 1)
  have hx : join P (Equiv.refl (Fin 1)) x = x := by simp [x]
  have hz := mem_sdiff.mp (h x)
  rw [hx] at hz
  apply hz.2
  apply mem_filter.mpr
  refine ⟨hz.1, f ∘ Fin.castAdd 1, g ∘ Fin.castAdd 1,
    fun _ _ h' => hf h', fun _ _ h' => hg h', fun i => ?_, fun i => ?_, fun i => ?_⟩
  · have hi := (mem_sdiff.mp (h (Fin.castAdd 1 i))).1
    rw [join_left] at hi; exact hi
  · apply hf; simp [x, Fin.lt_def]
  · apply hg; simp [x, Fin.lt_def]

private theorem blue_avoids {A : Board k} {P : Pattern m} {Q : Pattern n}
    (hn : 0 < n) (hq : First Q) (hA : ¬ Contains A (join P Q)) :
    ¬ Contains (A.filter (ready A P)) Q := by
  rintro ⟨r,c,hr,hc,h⟩
  let z : Fin n := ⟨0,hn⟩
  have hz := (mem_filter.mp (h z)).2
  rw [hq z rfl] at hz
  obtain ⟨f,g,hf,hg,hs,hfr,hgc⟩ := hz
  apply hA
  refine ⟨Fin.append f r, Fin.append g c, strict_append hf hr
    (fun i j => (hfr i).trans_le (hr.monotone (show z ≤ j from Nat.zero_le _))),
    strict_append hg hc
    (fun i j => (hgc i).trans_le (hc.monotone (show z ≤ j from Nat.zero_le _))), ?_⟩
  intro i
  induction i using Fin.addCases with
  | left x => simpa only [join_left, Fin.append_left] using hs x
  | right y => simpa only [join_right, Fin.append_right] using (mem_filter.mp (h y)).1

theorem corner {P : Pattern m} {Q : Pattern n} (hn : 0 < n) (hq : First Q)
    (hP : Bound (join P (Equiv.refl (Fin 1))) C) (hQ : Bound Q D) :
    Bound (join P Q) (C+D) := by
  intro a A hA
  let B := A.filter (ready A P)
  have red := hP a (A \ B) (red_avoids A P)
  have blue := hQ a B (blue_avoids hn hq hA)
  have card : ((A \ B).card : ℝ) + B.card = A.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show B ⊆ A from filter_subset _ _)
  rw [add_mul, ← card]
  exact add_le_add red blue


lemma extend_left {P : Pattern m} (Q : Pattern n) (hP : Bound (join P Q) C) :
    Bound P C := by
  intro a A hA
  apply hP
  rintro ⟨f,g,hf,hg,h⟩
  apply hA
  refine ⟨f ∘ Fin.castAdd n, g ∘ Fin.castAdd n,
    fun _ _ h' => hf h', fun _ _ h' => hg h', fun i => ?_⟩
  have hi := h (Fin.castAdd n i)
  rw [join_left] at hi
  exact hi

lemma extend {n : ℕ} (hm : m ≤ n) (P : Pattern m) (hP : ∀ Q : Pattern n, Bound Q C) :
    Bound P C := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hm
  exact extend_left (Equiv.refl (Fin r)) (hP _)

theorem family (q : ℕ) (hs : s ≤ r)
    (H : ∀ P : Pattern ((1+r)+1), Bound P C) :
    ∃ S : Finset (Pattern ((1+r)*q+(s+1))), S.card = r.factorial^q ∧
      ∀ Q ∈ S, First Q ∧ Bound Q (((q:ℝ)+1)*C) := by
  induction q with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add]
    refine ⟨{Equiv.refl (Fin (s+1))}, by simp, ?_⟩
    intro Q hQ
    rw [mem_singleton] at hQ
    subst Q
    simp only [Nat.cast_zero, zero_add, one_mul]
    exact ⟨first_id _, extend (by omega) _ H⟩
  | succ q ih =>
    obtain ⟨S,hsz,hgood⟩ := ih
    rw [show (1+r)*(q+1)+(s+1) = 1+r+((1+r)*q+(s+1)) by ring]
    let pref (P : Pattern r) := join (Equiv.refl (Fin 1)) P
    let f (x : Pattern r × Pattern ((1+r)*q+(s+1))) := join (pref x.1) x.2
    have hf : Function.Injective f := by
      intro x y h
      obtain ⟨l,r'⟩ := join_inj h
      exact Prod.ext (join_inj l).2 r'
    refine ⟨(univ ×ˢ S).image f, ?_, ?_⟩
    · rw [card_image_of_injective _ hf, card_product, hsz, card_univ]
      simp only [Pattern, Fintype.card_perm, Fintype.card_fin, pow_succ']
    intro Q hQ
    obtain ⟨⟨P,Q'⟩,hpair,rfl⟩ := mem_image.mp hQ
    obtain ⟨hfirst,hb⟩ := hgood Q' (mem_product.mp hpair).2
    refine ⟨first_join (first_join (first_id 1) (by decide) P) (by omega) Q', ?_⟩
    rw [show (((q+1:ℕ):ℝ)+1)*C = C + ((q:ℝ)+1)*C by push_cast; ring]
    exact corner (by omega) hfirst (H _) hb

theorem block_count {q r s : ℕ} (hk : k = (1+r)*q+(s+1)) (hs : s ≤ r)
    (H : ∀ P : Pattern ((1+r)+1), Bound P C) :
    ∃ S : Finset (Pattern k), S.card = r.factorial^q ∧
      ∀ Q ∈ S, Bound Q (((q:ℝ)+1)*C) := by
  subst k
  obtain ⟨S,hS,hb⟩ := family q hs H
  exact ⟨S,hS,fun Q hQ => (hb Q hQ).2⟩
end Maximal.Corner
