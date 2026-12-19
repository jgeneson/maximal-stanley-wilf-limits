module

public import Maximal.WindowRounding

@[expose] public section

noncomputable section
open Finset
namespace Maximal

/-- Extend the supported list to length c by repeating one of its vectors.
Divide that vector's probability equally among all its copies, so the
expectation of every coordinate stays the same. -/
private lemma pad_list {Z : Type} [Fintype Z] (p : Z → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hn : ∑ z, p z = 1)
    {c : ℕ} (hc : (univ.filter fun z => 0 < p z).card ≤ c) :
    ∃ (a : Fin c → Z) (q : Fin c → ℝ), (∀ z, 0 < p (a z)) ∧ (∀ z, 0 < q z) ∧
      ∀ v : Z → ℝ, ∑ z, q z * v (a z) = ∑ z, p z * v z := by
  classical
  let s := univ.filter fun z => 0 < p z
  obtain ⟨r,hr⟩ : ∃ z, 0 < p z := by
    by_contra! h
    have := sum_nonpos (s := univ) fun z _ => h z
    linarith
  have hr' : r ∈ s := mem_filter.mpr ⟨mem_univ _,hr⟩
  let t := s.erase r
  let m := c - t.card
  have ht : t.card < c := lt_of_lt_of_le (card_erase_lt_of_mem hr') hc
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt ht
  -- Each member of t gets one label. All m remaining labels represent r.
  let e : Fin c ≃ (↥t ⊕ Fin m) := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.add_sub_of_le ht.le).symm)
  let a : ↥t ⊕ Fin m → Z := Sum.elim (fun z => z.val) (fun _ => r)
  let q : ↥t ⊕ Fin m → ℝ := Sum.elim (fun z => p z.val) (fun _ => p r / m)
  have hpos (z : ↥t) : 0 < p z.val :=
    (mem_filter.mp (mem_erase.mp z.property).2).2
  have ha : ∀ z, 0 < p (a z) := by rintro (z|z); exact hpos z; exact hr
  have hq : ∀ z, 0 < q z := by rintro (z|z); exact hpos z; exact div_pos hr hm
  refine ⟨fun i => a (e i), fun i => q (e i), fun i => ha _, fun i => hq _, fun v => ?_⟩
  have hs : ∑ z ∈ s, p z * v z = ∑ z, p z * v z := by
    refine sum_subset (subset_univ _) fun z _ hz => ?_
    have h : p z = 0 := le_antisymm (not_lt.mp
      fun h => hz (mem_filter.mpr ⟨mem_univ _,h⟩)) (hp z)
    rw [h, zero_mul]
  rw [e.sum_comp (fun z => q z * v (a z)), Fintype.sum_sum_type,
    ← hs, ← sum_erase_add _ _ hr', sum_subtype (F := inferInstanceAs (Fintype ↥t)) t (fun _ => Iff.rfl)]
  simp only [a, q, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hm.ne']

theorem select_rows {R Z C : Type} [Fintype R] [Fintype Z] [Fintype C]
    (v : R → Z → C → ℝ) (p : R → Z → ℝ) {B : ℝ} (hb : 0 < B)
    (hv : ∀ i z j, 0 ≤ v i z j)
    (hp : ∀ i z, 0 ≤ p i z) (hn : ∀ i, ∑ z, p i z = 1)
    (hr : ∀ i, ∑ j, ∑ z, p i z * v i z j ≤ B)
    (hc : ∀ j, ∑ i, ∑ z, p i z * v i z j ≤ B) :
    ∃ f : R → Z, (∀ i, 0 < p i (f i)) ∧ (∀ i, ∑ j, v i (f i) j ≤ 6 * B) ∧
      ∀ j, ∑ i, v i (f i) j ≤ 6 * B := by
  classical
  let good (i : R) (z : Z) := ∑ j, v i z j ≤ 2 * B
  let q (i : R) (z : Z) := if good i z then p i z else 0
  let a (i : R) := ∑ z, q i z
  have hq (i : R) (z : Z) : 0 ≤ q i z := by unfold q; split <;> simp [hp]
  have ha (i : R) : 1 / 2 ≤ a i := by
    have ht : (∑ z, (p i z - q i z) * (2 * B)) ≤ B := by
      apply le_trans _ (hr i)
      rw [sum_comm (s := univ) (t := univ) (f := fun j z => p i z * v i z j)]
      apply sum_le_sum
      intro z _
      rw [← mul_sum]
      unfold q
      split
      · rw [sub_self, zero_mul]
        exact mul_nonneg (hp i z) (sum_nonneg (fun j _ => hv _ _ _))
      · rename_i h
        rw [sub_zero]
        exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (hp i z)
    rw [← sum_mul, sum_sub_distrib, hn] at ht
    change (1 - a i) * (2 * B) ≤ B at ht
    apply le_of_mul_le_mul_right _ hb
    linarith
  have ha' (i : R) : 0 < a i := by linarith [ha i]
  let w (i : R) (z : Z) := q i z / a i
  have hw (i : R) (z : Z) : 0 ≤ w i z := div_nonneg (hq _ _) (ha' i).le
  have hn' (i : R) : ∑ z, w i z = 1 := by
    unfold w
    rw [← sum_div]
    exact div_self (ha' i).ne'
  have hg (i : R) (z : Z) (h : 0 < w i z) : good i z ∧ 0 < p i z := by
    have ht : 0 < q i z := (div_pos_iff_of_pos_right (ha' i)).mp h
    unfold q at ht
    split at ht
    · exact ⟨by assumption, ht⟩
    · exact False.elim ((lt_irrefl _) ht)
  have hw' (i : R) (z : Z) : w i z ≤ 2 * p i z := by
    apply (div_le_iff₀ (ha' i)).mpr
    have : q i z ≤ p i z := by unfold q; split <;> simp [hp]
    nlinarith [mul_le_mul_of_nonneg_left (ha i) (hp i z)]
  have col (j : C) : ∑ i, ∑ z, w i z * v i z j ≤ 2 * B := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (hc j) (by norm_num : (0:ℝ) ≤ 2))
    simp only [mul_sum, ← mul_assoc]
    exact sum_le_sum fun i _ => sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_right (hw' i z) (hv _ _ _)
  -- Give all lists the same length, at least two and at least the longest retained length.
  let length (i : R) := (univ.filter fun z => 0 < w i z).card
  let c := max 2 (univ.sup length)
  have hc (i : R) : length i ≤ c :=
    (le_sup (f := length) (mem_univ i)).trans (le_max_right _ _)
  choose a b ha'pos hb' hmean using fun i => pad_list (w i) (hw i) (hn' i) (hc i)
  have hnorm (i : R) : ∑ z, b i z = 1 := by
    simpa only [mul_one, hn'] using hmean i (fun _ => 1)
  let u (i : R) (z : Fin c) := v i (a i z)
  have hsize (i : R) (z : Fin c) : ∑ j, |u i z j| ≤ 2 * B := by
    simp only [u, abs_of_nonneg (hv _ _ _)]
    exact (hg i _ (ha'pos i z)).1
  -- The discrepancy is at most twice the largest retained row sum.
  obtain ⟨f,hf⟩ := real_discrepancy u b (fun i z => (hb' i z).le) hnorm
    (by positivity : 0 ≤ 2 * B) hsize
  refine ⟨fun i => a i (f i), fun i => (hg i _ (ha'pos i (f i))).2, fun i => ?_, fun j => ?_⟩
  · exact (show ∑ j, u i (f i) j ≤ 2 * B from (hg i _ (ha'pos i (f i))).1).trans (by linarith)
  have hj : ∑ i, ∑ z, b i z * u i z j ≤ 2 * B := by
    apply le_trans _ (col j)
    exact sum_le_sum fun i _ => (hmean i fun z => v i z j).le
  change ∑ i, u i (f i) j ≤ 6 * B
  linarith [(abs_le.mp (hf j)).2]

end Maximal
