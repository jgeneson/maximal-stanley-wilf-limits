module

public import Maximal.Basic

@[expose] public section

/-! The midpoint rule, in the inherited order on any finite set of points.
The two budgets are the cardinality of a fibre and the mass in the fibre. -/
noncomputable section
open Finset
namespace Maximal

variable {ι : Type} [LinearOrder ι] {b : ℕ}

def center (s : Finset ι) (v : ι → ℝ) (x : ι) :=
  (∑ i ∈ s with i < x, v i) + v x / 2

lemma span_center {s : Finset ι} {v : ι → ℝ} (hv : ∀ i ∈ s, 0 ≤ v i)
    {x y : ι} (hx : x ∈ s) (hy : y ∈ s) (h : x < y) :
    (∑ i ∈ s with x ≤ i ∧ i ≤ y, v i) ≤ 2 * (center s v y - center s v x) := by
  let t := s.filter fun i => x < i ∧ i < y
  have he : s.filter (· < y) = (s.filter (· < x)) ∪ insert x t := by
    ext i
    simp only [mem_filter, mem_union, mem_insert, t]
    grind
  have hd : Disjoint (s.filter (· < x)) (insert x t) := by
    simp only [disjoint_left, mem_filter, mem_insert, t]
    grind
  have he' : s.filter (fun i => x ≤ i ∧ i ≤ y) = insert y (insert x t) := by
    ext i
    simp only [mem_filter, mem_insert, t]
    grind
  have hx' : x ∉ t := by simp [t]
  have hy' : y ∉ insert x t := by simp [t, h.ne']
  have hn : 0 ≤ ∑ i ∈ t, v i :=
    sum_nonneg fun i hi => hv i (mem_filter.mp hi).1
  unfold center
  rw [he', he, sum_union hd, sum_insert hy', sum_insert hx']
  linarith

lemma midpoint_cut (s : Finset ι) (v : ι → ℝ) (hb : 0 < b)
    (hv : ∀ i ∈ s, 0 < v i) (ht : ∑ i ∈ s, v i ≤ 2) :
    ∃ f : ι → Fin b, (∀ x ∈ s, ∀ y ∈ s, x < y → f x ≤ f y) ∧
      ∀ j, let t := s.filter fun i => f i = j
           t.card ≤ 1 ∨ ∑ i ∈ t, v i ≤ 4 / (b : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hn : ∀ i ∈ s, 0 ≤ v i := fun i hi => (hv i hi).le
  let a := fun x => center s v x * b / 2
  have ha (x) (hx : x ∈ s) : 0 ≤ a x ∧ a x < b := by
    have h₁ := sum_nonneg (s := s.filter (· < x)) (f := v) fun i hi => hn i (mem_filter.mp hi).1
    have h₂ : insert x (s.filter (· < x)) ⊆ s := insert_subset hx (filter_subset _ _)
    have h₃ := sum_le_sum_of_subset_of_nonneg h₂ (fun i hi _ => hn i hi)
    rw [sum_insert (by simp)] at h₃
    have h₄ := hv x hx
    dsimp [a, center]
    constructor
    · positivity
    · nlinarith [mul_pos (show 0 < 2 - ((∑ i ∈ s with i < x, v i) + v x / 2) by linarith) hb']
  let f : ι → Fin b := fun i => if hi : i ∈ s then
    ⟨⌊a i⌋₊, (Nat.floor_lt (ha i hi).1).mpr (ha i hi).2⟩ else ⟨0,hb⟩
  have hf (i) (hi : i ∈ s) : (f i).val = ⌊a i⌋₊ := by simp [f, hi]
  refine ⟨f, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [Fin.le_def, hf x hx, hf y hy]
    have h := span_center hn hx hy hxy
    have hz := sum_nonneg (s := s.filter fun i => x ≤ i ∧ i ≤ y) (f := v)
      fun i hi => hn i (mem_filter.mp hi).1
    exact Nat.floor_mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : center s v x ≤ center s v y) hb'.le) (by norm_num))
  · intro j t
    by_cases h : t.card ≤ 1
    · exact .inl h
    right
    have hne : t.Nonempty := card_pos.mp (by omega)
    let x := t.min' hne
    let y := t.max' hne
    have hx : x ∈ t := min'_mem _ _
    have hy : y ∈ t := max'_mem _ _
    have hx' := (mem_filter.mp hx).1
    have hy' := (mem_filter.mp hy).1
    have hxy : x < y := by
      obtain ⟨i,hi,l,hl,hil⟩ := one_lt_card.mp (lt_of_not_ge h)
      have h1 : x ≤ i := min'_le _ _ hi
      have h2 : i ≤ y := le_max' _ _ hi
      have h3 : x ≤ l := min'_le _ _ hl
      have h4 : l ≤ y := le_max' _ _ hl
      grind
    have hsub : t ⊆ s.filter (fun i => x ≤ i ∧ i ≤ y) :=
      fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, min'_le _ _ hi, le_max' _ _ hi⟩
    have he : ⌊a y⌋₊ = ⌊a x⌋₊ := by
      rw [← hf y hy', ← hf x hx', (mem_filter.mp hy).2, (mem_filter.mp hx).2]
    have hu := Nat.lt_floor_add_one (a y)
    rw [he] at hu
    have hl := Nat.floor_le (ha x hx').1
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hn i (mem_filter.mp hi).1)).trans
      ((span_center hn hx' hy' hxy).trans ?_)
    rw [le_div_iff₀ hb']
    unfold a at hl hu
    linarith

end Maximal
