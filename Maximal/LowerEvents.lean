module

public import Maximal.LowerMark
public import Maximal.LowerCore

@[expose] public section

noncomputable section
open Finset
namespace Maximal.Lower
open scoped Classical

/-! The rectangles forced by an occurrence whose groups carry specified marks. -/
abbrev Rectangle := Node × Node
def req (h : ℕ) (S : Grid) (m n : Lab) : Finset Rectangle :=
  S.biUnion fun e => spine h (m e.1) ×ˢ spine h (n e.2)

variable {k h d : ℕ} {S : Grid} {m n : Lab}

lemma Core.degree (hd : Core S d) : d ≤ #(cols S) := by
  obtain ⟨e,he⟩ := hd.1
  refine (hd.2.1 e.1 (mem_image_of_mem _ he)).trans ?_
  apply card_le_card_of_injOn Prod.snd
  · intro y hy
    exact mem_image_of_mem _ (mem_filter.mp hy).1
  intro a ha b hb e
  exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) e

lemma req_size (hd : Core S d) (hm : Admissible h (rows S) m)
    (hn : Admissible h (cols S) n) :
    d * (#(tree h (rows S) m) + #(tree h (cols S) n)) ≤ 2 * #(req h S m n) := by
  have u : d * #(tree h (rows S) m) ≤ #(req h S m n) := by
    apply mul_card_image_le_card_of_maps_to (f := Prod.fst)
    · intro z hz
      obtain ⟨e,he,hu⟩ := mem_biUnion.mp hz
      exact mem_biUnion.mpr ⟨e.1,mem_image_of_mem _ he,(mem_product.mp hu).1⟩
    intro x hx
    obtain ⟨a,ha,ha'⟩ := mem_biUnion.mp hx
    refine (hd.2.1 _ ha).trans ?_
    apply card_le_card_of_injOn fun e => (x,n e.2)
    · intro i hi
      obtain ⟨his,hia⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,his,mem_product.mpr
        ⟨hia.symm ▸ ha',hn.in_tree (mem_image_of_mem _ his)⟩⟩,rfl⟩
    intro i hi j hj he
    obtain ⟨his,hia⟩ := mem_filter.mp hi
    obtain ⟨hjs,hja⟩ := mem_filter.mp hj
    exact Prod.ext (hia.trans hja.symm) (hn.inj (mem_image_of_mem _ his)
      (mem_image_of_mem _ hjs) (congrArg Prod.snd he))
  have v : d * #(tree h (cols S) n) ≤ #(req h S m n) := by
    apply mul_card_image_le_card_of_maps_to (f := Prod.snd)
    · intro z hz
      obtain ⟨e,he,hu⟩ := mem_biUnion.mp hz
      exact mem_biUnion.mpr ⟨e.2,mem_image_of_mem _ he,(mem_product.mp hu).2⟩
    intro x hx
    obtain ⟨a,ha,ha'⟩ := mem_biUnion.mp hx
    refine (hd.2.2 _ ha).trans ?_
    apply card_le_card_of_injOn fun e => (m e.1,x)
    · intro i hi
      obtain ⟨his,hia⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,his,mem_product.mpr
        ⟨hm.in_tree (mem_image_of_mem _ his), hia.symm ▸ ha'⟩⟩,rfl⟩
    intro i hi j hj he
    obtain ⟨his,hia⟩ := mem_filter.mp hi
    obtain ⟨hjs,hja⟩ := mem_filter.mp hj
    exact Prod.ext (hm.inj (mem_image_of_mem _ his)
      (mem_image_of_mem _ hjs) (congrArg Prod.fst he)) (hia.trans hja.symm)
  rw [Nat.mul_add,two_mul]
  exact Nat.add_le_add u v

def cells (P : Pattern k) (f g : Fin k → ℕ) :=
  univ.image fun i => (f i,g (P i))

def labels (h : ℕ) (R : Finset ℕ) (f : Fin k → ℕ) : Finset Lab :=
  (univ.filter (StrictMono : (Fin k → Fin (2^h)) → Prop)).image fun r => mark r f R

def matrix (h : ℕ) (X : Finset Rectangle) : Board (2^h) :=
  univ.filter fun z => path h z.1.val ×ˢ path h z.2.val ⊆ X

variable {P : Pattern k} {f g : Fin k → ℕ}

lemma sub_rows (hS : S ⊆ cells P f g) : rows S ⊆ univ.image f := by
  intro a ha
  obtain ⟨e,he,rfl⟩ := mem_image.mp ha
  obtain ⟨i,_,rfl⟩ := mem_image.mp (hS he)
  exact mem_image_of_mem _ (mem_univ i)

lemma sub_cols (hS : S ⊆ cells P f g) : cols S ⊆ univ.image g := by
  intro a ha
  obtain ⟨e,he,rfl⟩ := mem_image.mp ha
  obtain ⟨i,_,rfl⟩ := mem_image.mp (hS he)
  exact mem_image_of_mem _ (mem_univ (P i))

lemma labels_ok {R : Finset ℕ} (hf : Monotone f) (ht : R ⊆ univ.image f)
    (m : Lab) (he : m ∈ labels h R f) : Admissible h R m := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp he
  exact mark_admissible ht (mem_filter.mp hr).2 hf

lemma forced (hS : S ⊆ cells P f g) {X : Finset Rectangle} (he : Contains (matrix h X) P) :
    ∃ m ∈ labels h (rows S) f, ∃ n ∈ labels h (cols S) g, req h S m n ⊆ X := by
  obtain ⟨r,c,hr,hc,he⟩ := he
  refine ⟨mark r f (rows S),mem_image.mpr ⟨r,by simp [hr],rfl⟩,
    mark c g (cols S),mem_image.mpr ⟨c,by simp [hc],rfl⟩,?_⟩
  intro z hz
  obtain ⟨e,heS,hz⟩ := mem_biUnion.mp hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp (hS heS)
  have h₁ := (mark_spec r (sub_rows hS) (mem_image_of_mem Prod.fst heS)).1 i rfl
  have h₂ := (mark_spec c (sub_cols hS) (mem_image_of_mem Prod.snd heS)).1 (P i) rfl
  exact (mem_filter.mp (he i)).2 (product_subset_product (spine_sub h₁) (spine_sub h₂) hz)

end Maximal.Lower
