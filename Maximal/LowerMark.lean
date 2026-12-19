module

public import Maximal.LowerTree

@[expose] public section

noncomputable section
open Finset
namespace Maximal.Lower
open scoped Classical

/-! Each nonempty group of selected coordinates has a common dyadic ancestor
with its midpoint in the convex hull of that group. -/

variable {k h : ℕ}

/-- With zero-based indices this is the start of the right half.
For a singleton it is the unique index. -/
def center (x : Node) : ℕ :=
  if x.1 = 0 then x.2 else (2*x.2+1)*2^(x.1-1)

def Describes (r : Fin k → Fin (2^h)) (f : Fin k → ℕ) (a : ℕ) (x : Node) :=
  (∀ i, f i = a → x ∈ path h (r i).val) ∧
  (∃ i, f i = a ∧ (r i).val ≤ center x ∧ (0 < x.1 → (r i).val < center x)) ∧
   ∃ i, f i = a ∧ center x ≤ (r i).val

lemma exists_mark (r : Fin k → Fin (2^h)) (f : Fin k → ℕ) (a : ℕ)
    (ha : a ∈ univ.image f) : ∃ x, Describes r f a x := by
  obtain ⟨i,_,hi⟩ := mem_image.mp ha
  let good := fun e : ℕ => ∃ q, ∀ j, f j = a → q = (r j).val/2^e
  have gh : good h := ⟨0,fun j _ => (Nat.div_eq_of_lt (r j).isLt).symm⟩
  have ex : ∃ e, good e := ⟨h,gh⟩
  let e := Nat.find ex
  have he : e ≤ h := Nat.find_min' ex gh
  have ge : good e := Nat.find_spec ex
  have em : ∀ u, u < e → ¬good u := fun u hu => Nat.find_min ex hu
  obtain ⟨q,hq⟩ := ge
  refine ⟨(e,q),fun j hj => mem_path.mpr ⟨he,hq j hj⟩,?_⟩
  clear_value e
  cases e with
  | zero =>
    have t : center (0,q) = (r i).val := by simp [center,hq i hi]
    exact ⟨⟨i,hi,t.ge,by simp⟩,⟨i,hi,t.le⟩⟩
  | succ e =>
    have hc : center (e+1,q) = (2*q+1)*2^e := by simp [center]
    have ht (j) (hj : f j = a) : (r j).val/2^e /2 = q := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
      exact (hq _ hj).symm
    rw [hc]
    constructor
    · have left : ∃ j, f j = a ∧ (r j).val < (2*q+1)*2^e := by
        by_contra! hl
        apply em e (by omega)
        refine ⟨2*q+1,fun j hj => ?_⟩
        have := (Nat.le_div_iff_mul_le (show 0 < 2^e by positivity)).mpr (hl j hj)
        have := ht j hj
        omega
      obtain ⟨j,hj,hleft⟩ := left
      exact ⟨j,hj,hleft.le,fun _ => hleft⟩
    · by_contra! hr
      apply em e (by omega)
      refine ⟨2*q,fun j hj => ?_⟩
      have := (Nat.div_lt_iff_lt_mul (show 0 < 2^e by positivity)).mpr (hr j hj)
      have := ht j hj
      omega

abbrev Lab := ℕ → Node

def mark (r : Fin k → Fin (2^h)) (f : Fin k → ℕ) (R : Finset ℕ) : Lab :=
  fun a => if ha : a ∈ R ∧ a ∈ univ.image f
    then (exists_mark r f a ha.2).choose else (0,0)

lemma mark_spec {a : ℕ} {R : Finset ℕ} {f : Fin k → ℕ} (r : Fin k → Fin (2^h))
    (hf : R ⊆ univ.image f) (ha : a ∈ R) : Describes r f a (mark r f R a) := by
  unfold mark
  rw [dite_eq_left (show a ∈ R ∧ a ∈ univ.image f from ⟨ha,hf ha⟩)]
  exact (exists_mark r f a (hf ha)).choose_spec

def Admissible (h : ℕ) (R : Finset ℕ) (m : Lab) :=
  StrictMonoOn (center ∘ m) (R : Set ℕ) ∧
  (∀ a ∈ R, ∃ i : Fin (2^h), m a ∈ path h i.val) ∧
  (∀ a ∉ R, m a = (0,0))

lemma mark_admissible {R : Finset ℕ} {f : Fin k → ℕ} {r : Fin k → Fin (2^h)}
    (hf : R ⊆ univ.image f) (hr : StrictMono r) (hmono : Monotone f) :
    Admissible h R (mark r f R) := by
  refine ⟨?_,?_,?_⟩
  · intro a ha b hb hab
    obtain ⟨i,hi,hi'⟩ := (mark_spec r hf ha).2.2
    obtain ⟨j,hj,hj',_⟩ := (mark_spec r hf hb).2.1
    have e : i < j := hmono.reflect_lt (by rwa [hi,hj])
    exact lt_of_le_of_lt hi' (lt_of_lt_of_le (hr e) hj')
  · intro a ha
    obtain ⟨i,hi,_⟩ := (mark_spec r hf ha).2.1
    exact ⟨r i,(mark_spec r hf ha).1 i hi⟩
  · intro a ha
    simp [mark,ha]

def tree (h : ℕ) (R : Finset ℕ) (m : Lab) := R.biUnion fun a => spine h (m a)

variable {R : Finset ℕ} {m n : Lab}

lemma Admissible.unique (hm : Admissible h R m) (hn : Admissible h R n)
    (e : R.image m = R.image n) : m = n := by
  let u := fun i : ↥R => center (m i)
  let v := fun i : ↥R => center (n i)
  have hu : StrictMono u := fun i j hij => hm.1 i.prop j.prop hij
  have hv : StrictMono v := fun i j hij => hn.1 i.prop j.prop hij
  have eq : u = v := by
    apply (hu.range_inj_of_wellFoundedLT hv).mp
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨j,hj,hj'⟩ := mem_image.mp (e ▸ (mem_image_of_mem m i.prop) : m i ∈ R.image n)
      exact ⟨⟨j,hj⟩,congrArg center hj'⟩
    · rintro ⟨i,rfl⟩
      obtain ⟨j,hj,hj'⟩ := mem_image.mp (e.symm ▸ (mem_image_of_mem n i.prop) : n i ∈ R.image m)
      exact ⟨⟨j,hj⟩,congrArg center hj'⟩
  funext a
  by_cases ha : a ∈ R
  · obtain ⟨j,hj,hj'⟩ := mem_image.mp (e ▸ (mem_image_of_mem m ha) : m a ∈ R.image n)
    have hja : j = a := congrArg Subtype.val (hv.injective
      (show v ⟨j,hj⟩ = v ⟨a,ha⟩ from (congrArg center hj').trans (congrFun eq ⟨a,ha⟩)))
    rwa [hja, eq_comm] at hj'
  · rw [hm.2.2 a ha,hn.2.2 a ha]

lemma Admissible.inj (hm : Admissible h R m) : Set.InjOn m (R : Set ℕ) :=
  fun _ ha _ hb e => hm.1.injOn ha hb (congrArg center e)

lemma Admissible.in_tree (hm : Admissible h R m) {a : ℕ} (ha : a ∈ R) :
    m a ∈ spine h (m a) := by
  obtain ⟨_,hi⟩ := hm.2.1 a ha
  exact self_mem_spine (mem_path.mp hi).1

lemma Admissible.sub (hm : Admissible h R m) : R.image m ⊆ tree h R m := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  exact mem_biUnion.mpr ⟨a,ha,hm.in_tree ha⟩

lemma Admissible.size (hm : Admissible h R m) : R.card ≤ #(tree h R m) := by
  simpa [card_image_of_injOn hm.inj] using card_le_card hm.sub

lemma Admissible.closed (hm : Admissible h R m) : Closed h (tree h R m) := by
  intro x hx
  obtain ⟨a,ha,he⟩ := mem_biUnion.mp hx
  obtain ⟨i,hi⟩ := hm.2.1 a ha
  rcases spine_closed i.isLt hi x he with hroot | ⟨hle,hup⟩
  · exact .inl hroot
  · exact .inr ⟨hle,mem_biUnion.mpr ⟨a,ha,hup⟩⟩

/-- A nonempty marked tree contains the root, whose presence costs no bit. -/
lemma Admissible.root (hm : Admissible h R m) (hr : R.Nonempty) :
    (h,0) ∈ tree h R m := by
  obtain ⟨i,hi⟩ := hr
  have hv := hm.closed.visited (hm.sub (mem_image_of_mem m hi))
  by_contra he
  cases h <;> simp [visit,he] at hv

def word (h : ℕ) (R : Finset ℕ) (m : Lab) :=
  encode (tree h R m) (R.image m) h 0

/-- Decode the row tree first. Its child bits determine where the column word starts. -/
lemma Admissible.read (hm : Admissible h R m) (hn : Admissible h R n)
    (hr : R.Nonempty) {a b : List Triple} (he : word h R m ++ a = word h R n ++ b) :
    m = n ∧ a = b := by
  have e := iff_of_true (hm.root hr) (hn.root hr)
  obtain ⟨hab,hmn⟩ := read_subtree e he
  have hnm := (read_subtree e.symm he.symm).2
  refine ⟨hm.unique hn (Subset.antisymm ?_ ?_),hab⟩
  · intro x hx
    exact (hmn x (hm.closed.visited (hm.sub hx))).mp hx
  · intro x hx
    exact (hnm x (hn.closed.visited (hn.sub hx))).mp hx

def nodes (h : ℕ) (R C : Finset ℕ) (z : Lab × Lab) :=
  #(tree h R z.1) + #(tree h C z.2)

/-- Two marked trees with w nodes in all use a single word of 3w bits. -/
theorem pair_count {C : Finset ℕ} (hr : R.Nonempty) (hc : C.Nonempty)
    {U V : Finset Lab} (hu : ∀ m ∈ U, Admissible h R m)
    (hv : ∀ n ∈ V, Admissible h C n) (w : ℕ) :
    #((U ×ˢ V).filter fun z => nodes h R C z = w) ≤ 2^(3*w) := by
  let F := (U ×ˢ V).filter fun z => nodes h R C z = w
  have row (z : F) : Admissible h R z.val.1 :=
    hu _ (mem_product.mp (mem_filter.mp z.property).1).1
  have col (z : F) : Admissible h C z.val.2 :=
    hv _ (mem_product.mp (mem_filter.mp z.property).1).2
  let code (z : F) : List.Vector Triple w :=
    ⟨word h R z.val.1 ++ word h C z.val.2, by
      rw [List.length_append,word,word,(row z).closed.length_encode,(col z).closed.length_encode]
      exact (mem_filter.mp z.property).2⟩
  have hi : Function.Injective code := by
    intro x y he
    have e : word h R x.val.1 ++ word h C x.val.2 = word h R y.val.1 ++ word h C y.val.2 :=
      congrArg Subtype.val he
    obtain ⟨hr',hc'⟩ := (row x).read (row y) hr e
    have t := (col x).read (col y) hc (a:=[]) (b:=[]) (by simpa using hc')
    exact Subtype.ext (Prod.ext hr' t.1)
  have hc' := Fintype.card_le_of_injective ((Equiv.vectorEquivFin Triple w) ∘ code)
    ((Equiv.vectorEquivFin Triple w).injective.comp hi)
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] at hc'
  rw [pow_mul]
  exact hc'

end Maximal.Lower
