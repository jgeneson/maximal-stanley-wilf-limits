module

public import Maximal.Row
public import Maximal.WindowDefs

@[expose] public section

/-! Ordered placement of pattern fibres in the host. The labels are arbitrary.
Their order is induced by the pattern coordinates rather than by an additional
order on labels. This allows unused child labels without renumbering. -/
noncomputable section
namespace Maximal
open Finset
variable {k u b d D : ℕ} {R C : Type} [DecidableEq R] [DecidableEq C]

def OrderedAxis (e : Pattern k) (f : Fin k → R) (I : R → Finset (Fin u)) : Prop :=
  ∀ x y, e x < e y → f x ≠ f y → ∀ i ∈ I (f x), ∀ j ∈ I (f y), i < j

lemma ordered_split {e : Pattern k} {f : Fin k → R} {I : R → Finset (Fin u)}
    (h : OrderedAxis e f I) {a : Fin k → Fin b} {X : R → Fin b → Finset (Fin u)}
    (ha : ∀ x y, f x = f y → e x < e y → a x ≤ a y)
    (hx : ∀ r, Children d (I r) (X r)) :
    OrderedAxis e (splitAt f a) (fun q => X q.1 q.2) := by
  intro x y hxy hne i hi j hj
  by_cases eq : f x = f y
  · have lt : a x < a y := lt_of_le_of_ne (ha x y eq hxy)
      (fun h' => hne (Prod.ext eq h'))
    change i ∈ X (f x) (a x) at hi
    rw [eq] at hi
    exact (hx (f y)).2 _ _ lt _ hi _ hj
  · exact h x y hxy eq i (((hx _).1 _).2.1 hi) j (((hx _).1 _).2.1 hj)

def SizeBudget (b D : ℕ) (f : Fin k → R) : Prop :=
  ∀ r, (fibre f r).card ≤ 1 ∨ (fibre f r).card * 4^D ≤ b^D

lemma size_step {f : Fin k → R} {a : Fin k → Fin b}
    (h : SizeBudget b (D+1) f) (hb : 0 < b)
    (ha : ∀ r i, let t := fibre (splitAt f a) (r,i)
      t.card ≤ 1 ∨ (t.card:ℝ) * b ≤ 4 * (fibre f r).card) :
    SizeBudget b D (splitAt f a) := by
  rintro ⟨r,i⟩
  have hsub : fibre (splitAt f a) (r,i) ⊆ fibre f r := by
    intro x hx
    exact inFibre.mpr (congrArg Prod.fst (inFibre.mp hx))
  rcases h r with hc|hc
  · exact Or.inl ((card_le_card hsub).trans hc)
  rcases ha r i with hd|hd
  · exact Or.inl hd
  have ht : (fibre (splitAt f a) (r,i)).card * b ≤ 4 * (fibre f r).card := by
    exact_mod_cast hd
  right
  apply Nat.le_of_mul_le_mul_right _ hb
  rw [pow_succ, pow_succ] at hc
  nlinarith [Nat.mul_le_mul_right (4^D) ht]

lemma dense_entry {A : Board u} {η : ℝ} (he : 0 < η) {I J : Finset (Fin u)}
    (hi : I.Nonempty) (hj : J.Nonempty) (h : density A η I J < 1) :
    ∃ x ∈ I, ∃ y ∈ J, (x,y) ∈ A := by
  by_contra! hf
  have hd : Disjoint (I ×ˢ J) A := by
    rw [disjoint_left]
    rintro ⟨x,y⟩ hp
    exact hf x (mem_product.mp hp).1 y (mem_product.mp hp).2
  have h1 : 0 < I.card := card_pos.mpr hi
  have h2 : 0 < J.card := card_pos.mpr hj
  rw [density, sdiff_eq_self_of_disjoint hd, card_product, Nat.cast_mul,
    div_self (by positivity)] at h
  linarith

lemma finish_axis {e : Pattern k} {f : Fin k → R} {I : R → Finset (Fin u)}
    (ho : OrderedAxis e f I) (hs : SizeBudget b 0 f)
    {w : Fin k → Fin u} (hw : ∀ i, w i ∈ I (f i)) :
    ∀ x y, e x < e y → w x < w y := by
  intro x y hxy
  apply ho x y hxy _ _ (hw x) _ (hw y)
  intro h
  have he : (fibre f (f y)).card ≤ 1 := by simpa [or_self] using hs (f y)
  exact hxy.ne (congrArg e (card_le_one.mp he x (inFibre.mpr h) y (inFibre.mpr rfl)))

lemma finish {A : Board u} {η M : ℝ} {P : Pattern k} (he : 0 < η) (hm : M < 1)
    [Fintype C] {f : Fin k → R} {g : Fin k → C}
    {I : R → Finset (Fin u)} {J : C → Finset (Fin u)}
    (hi : ∀ r, (I r).Nonempty) (hj : ∀ c, (J c).Nonempty)
    (ho : OrderedAxis (Equiv.refl _) f I) (hp : OrderedAxis P g J)
    (hs : SizeBudget b 0 f) (ht : SizeBudget b 0 g)
    (hr : ∀ r, ∑ c, wt f g r c * density A η (I r) (J c) ≤ M) :
    Contains A P := by
  have h (x) : density A η (I (f x)) (J (g x)) < 1 := by
    have hn (c) : 0 ≤ density A η (I (f x)) (J c) := by unfold density; positivity
    apply lt_of_le_of_lt _ hm
    refine le_trans (le_mul_of_one_le_left (hn _) (point_le_wt f g x)) ?_
    exact (single_le_sum (fun c _ => mul_nonneg (wt_nonneg f g (f x) c) (hn c))
      (mem_univ _)).trans (hr (f x))
  choose r hr' c hc hm' using fun x => dense_entry he (hi _) (hj _) (h x)
  refine ⟨r,fun i => c (P.symm i), fun {_ _} hxy => finish_axis ho hs hr' _ _ hxy, ?_, ?_⟩
  · intro x y hxy
    exact finish_axis hp ht hc _ _ (by simpa using hxy)
  · intro i
    simpa using hm' i

end Maximal
