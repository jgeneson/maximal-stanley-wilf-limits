module

public import Mathlib

@[expose] public section

/-! Rounding one choice per row. We first prove the two-sided discrepancy
inequality for rational entries and probabilities. We then extend it to real
data by continuity and apply it to the lists of retained choices. -/

noncomputable section
open Finset
namespace Maximal

private theorem shrink {Z E : Type} [Fintype Z] [Fintype E]
    (v : Z → E → ℚ) (x : Z → ℚ) (hx : ∀ z, 0 ≤ x z)
    (h : Fintype.card E < (univ.filter fun z => 0 < x z).card) :
    ∃ y : Z → ℚ, (∀ z, 0 ≤ y z) ∧ (∀ z, 0 < y z → 0 < x z) ∧
      (univ.filter fun z => 0 < y z).card < (univ.filter fun z => 0 < x z).card ∧
      ∀ e, ∑ z, y z * v z e = ∑ z, x z * v z e := by
  classical
  let S := univ.filter fun z => 0 < x z
  have dep : ¬LinearIndependent ℚ (fun z : S => v z) := by
    intro hi
    have := hi.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_coe] at this
    exact h.not_ge this
  obtain ⟨f, hf, i, hi⟩ := Fintype.not_linearIndependent_iff.mp dep
  obtain ⟨g, hg, hgi⟩ : ∃ g : S → ℚ, ∑ j, g j • v j = 0 ∧ 0 < g i := by
    rcases hi.lt_or_gt with hl|hl
    · exact ⟨-f, by simpa [neg_smul, sum_neg_distrib] using congrArg Neg.neg hf, neg_pos.mpr hl⟩
    exact ⟨f, hf, hl⟩
  let d (z : Z) := if hz : z ∈ S then g ⟨z,hz⟩ else 0
  have gd (j : S) : d j = g j := by simp [d, j.property]
  have zd (z : Z) (hz : z ∉ S) : d z = 0 := by simp [d, hz]
  have ds (e : E) : ∑ z, d z * v z e = 0 := by
    rw [← sum_subset (subset_univ S) (fun z _ hz => by rw [zd z hz, zero_mul]),
      sum_subtype S (fun _ => Iff.rfl)]
    simpa only [gd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
      congrFun hg e
  let pos := univ.filter (fun z => 0 < d z)
  obtain ⟨j,hj,hmin⟩ := exists_min_image pos (fun z => x z / d z)
    ⟨i, by simp [pos, gd, hgi]⟩
  have dj : 0 < d j := (mem_filter.mp hj).2
  let t := x j / d j
  have ht : 0 ≤ t := div_nonneg (hx _) dj.le
  let y (z : Z) := x z - t * d z
  have hy (z : Z) : 0 ≤ y z := by
    apply sub_nonneg.mpr
    by_cases hdz : 0 < d z
    · exact (le_div_iff₀ hdz).mp (hmin _ (mem_filter.mpr ⟨mem_univ z, hdz⟩))
    exact (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hdz)).trans (hx z)
  have sub (z : Z) (hz : 0 < y z) : 0 < x z := by
    by_contra h0
    have hdz := zd z (by simp [S, h0])
    exact h0 (by simpa [y, hdz] using hz)
  refine ⟨y, hy, sub, card_lt_card ⟨?_, ?_⟩, ?_⟩
  · exact fun z hz => mem_filter.mpr ⟨mem_univ z, sub z (mem_filter.mp hz).2⟩
  · intro hc
    have hjS : j ∈ S := by
      by_contra hd
      exact dj.ne' (zd j hd)
    have := (mem_filter.mp (hc hjS)).2
    simp [y, t, div_mul_cancel₀ _ dj.ne'] at this
  · intro e
    simp only [y, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, ds, mul_zero, sub_zero]


variable {R Z C : Type} [Fintype R] [Fintype Z] [Fintype C]

/-- A row with only one remaining choice cannot change the sum.
For any other row the sum of the absolute entries bounds the change. -/
private def rowCost (x : Z → ℚ) (v : Z → ℚ) : ℚ :=
  let s := univ.filter fun z => 0 < x z
  if s.card ≤ 1 then 0 else ∑ z ∈ s, |v z|

private lemma row_error (x v : Z → ℚ) (hx : ∀ z, 0 ≤ x z)
    (ht : ∑ z, x z = 1) (a : Z) (ha : 0 < x a) :
    |v a - ∑ z, x z * v z| ≤ rowCost x v := by
  classical
  let s := univ.filter fun z => 0 < x z
  have ha' : a ∈ s := mem_filter.mpr ⟨mem_univ _,ha⟩
  have hz (z : Z) (hn : z ∉ s) : x z = 0 :=
    le_antisymm (not_lt.mp fun h => hn (mem_filter.mpr ⟨mem_univ _,h⟩)) (hx z)
  have hs (g : Z → ℚ) (hg : ∀ z ∉ s, g z = 0) : ∑ z, g z = ∑ z ∈ s, g z :=
    (sum_subset (subset_univ _) (fun i _ hi => hg i hi)).symm
  rw [hs _ (fun z hn => by rw [hz z hn, zero_mul])]
  change _ ≤ if s.card ≤ 1 then 0 else ∑ z ∈ s, |v z|
  split
  · rename_i h
    have e : s = {a} := eq_singleton_iff_unique_mem.mpr
      ⟨ha',fun z h' => card_le_one.mp h z h' a ha'⟩
    rw [hs _ hz,e,sum_singleton] at ht
    simp [e,ht]
  have he : v a = ∑ z ∈ s, (if z = a then 1 else 0 : ℚ) * v z := by
    simp [ite_mul,ha']
  conv_lhs => arg 1; lhs; rw [he]
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  rw [← sub_mul, abs_mul]
  have hle : x z ≤ 1 := (single_le_sum (f := x) (fun i _ => hx i) (mem_univ z)).trans ht.le
  have h : |(if z = a then 1 else 0 : ℚ) - x z| ≤ 1 := by
    split <;> exact abs_le.mpr (by constructor <;> linarith [hx z])
  exact mul_le_of_le_one_left (abs_nonneg _) h

private lemma row_budget (x : Z → ℚ) (v : Z → C → ℚ) (ht : ∑ z, x z = 1)
    {B : ℚ} (hb : 0 ≤ B) (hv : ∀ z, ∑ j, |v z j| ≤ B) (H : Finset C) :
    ∑ j ∈ H, rowCost x (fun z => v z j) ≤
      ((univ.filter fun z => 0 < x z).card - (1 : ℚ)) * (2 * B) := by
  let s := univ.filter fun z => 0 < x z
  have hn : s.Nonempty := by
    by_contra! h
    have : ∑ z, x z ≤ 0 := sum_nonpos fun z _ =>
      not_lt.mp fun hp => by have : z ∈ s := mem_filter.mpr ⟨mem_univ _,hp⟩; simp [h] at this
    linarith
  change _ ≤ ((s.card:ℚ) - 1) * (2 * B)
  by_cases h : s.card ≤ 1
  · have eq : s.card = 1 := le_antisymm h (card_pos.mpr hn)
    simp [rowCost, show (univ.filter fun z => 0 < x z).card = 1 from eq,eq]
  have hc : (2:ℚ) ≤ s.card := by exact_mod_cast (show 2 ≤ s.card by omega)
  simp only [rowCost, show ¬(univ.filter fun z => 0 < x z).card ≤ 1 from h, ite_false]
  rw [sum_comm]
  calc
    _ ≤ ∑ _z ∈ s, B := sum_le_sum fun z _ =>
      (sum_le_sum_of_subset_of_nonneg (subset_univ H) (fun _ _ _ => abs_nonneg _)).trans (hv z)
    _ = s.card * B := by simp
    _ ≤ _ := by nlinarith

/-- The rational multicolour discrepancy inequality. With each expectation
fixed, drop its constraint as soon as all choices still possible give error
at most 2B. Each other coordinate costs more than 2B across the undecided
rows. There are fewer such coordinates than free variables. -/
theorem rational_discrepancy (v : R → Z → C → ℚ) (p : R → Z → ℚ)
    (hp : ∀ i z, 0 ≤ p i z) (hn : ∀ i, ∑ z, p i z = 1)
    {B : ℚ} (hb : 0 ≤ B) (hv : ∀ i z, ∑ j, |v i z j| ≤ B) :
    ∃ f : R → Z, ∀ j, |(∑ i, v i (f i) j) - ∑ i, ∑ z, p i z * v i z j| ≤ 2 * B := by
  classical
  let S (x : R × Z → ℚ) := univ.filter fun a => 0 < x a
  let V (a : R × Z) := v a.1 a.2
  let E (j : C) := ∑ i, ∑ z, p i z * v i z j
  let done (x : R × Z → ℚ) (j : C) := ∀ f : R → Z, (∀ i, 0 < x (i, f i)) →
    |(∑ i, v i (f i) j) - E j| ≤ 2 * B
  let ok (x : R × Z → ℚ) : Prop :=
    (∀ a, 0 ≤ x a) ∧ (∀ i, ∑ z, x (i,z) = 1) ∧
    ∀ j, done x j ∨ (∑ a, x a * V a j = E j)
  have init : ∃ n, ∃ x, ok x ∧ (S x).card = n := by
    refine ⟨_, fun a => p a.1 a.2, ⟨fun a => hp _ _, hn, fun j => Or.inr ?_⟩, rfl⟩
    rw [Fintype.sum_prod_type]
  obtain ⟨x, ⟨hx,hx1,hbound⟩, hmin⟩ := Nat.find_spec init
  let H := univ.filter fun j => ¬ done x j
  have limit (j : C) (hj : j ∈ H) : ∑ a, x a * V a j = E j :=
    (hbound j).resolve_left (mem_filter.mp hj).2
  have hdone (j : C) : done x j := by
    by_contra hj
    have hH : H.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
    let cost (i : R) (j : C) := rowCost (fun z => x (i,z)) (fun z => v i z j)
    let s (i : R) := univ.filter fun z => 0 < x (i,z)
    have total : ∑ i, ((s i).card : ℚ) = (S x).card := by
      norm_cast
      simp only [s, S, card_filter, Fintype.sum_prod_type]
    have gap : (H.card : ℚ) * (2*B) < ((S x).card - (Fintype.card R : ℚ)) * (2*B) := by
      calc
        _ = ∑ _ ∈ H, 2*B := by simp
        _ < ∑ l ∈ H, ∑ i, cost i l := by
          apply sum_lt_sum_of_nonempty hH
          intro l hl
          by_contra! h
          apply (mem_filter.mp hl).2
          intro f hf
          rw [← limit l hl, Fintype.sum_prod_type, ← sum_sub_distrib]
          refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans h)
          exact fun i _ => row_error _ _ (fun z => hx (i,z)) (hx1 i) (f i) (hf i)
        _ ≤ ∑ i, (((s i).card:ℚ)-1)*(2*B) := by
          rw [sum_comm]
          exact sum_le_sum fun i _ => row_budget _ _ (hx1 i) hb (hv i) H
        _ = _ := by rw [← sum_mul, sum_sub_distrib, total]; simp
    have count : Fintype.card (R ⊕ ↥H) < (S x).card := by
      have g := lt_of_mul_lt_mul_right gap (by positivity)
      rw [Fintype.card_sum, Fintype.card_coe]
      have g' : (Fintype.card R : ℚ) + H.card < (S x).card := by linarith
      exact_mod_cast g'
    let A (a : R × Z) : R ⊕ ↥H → ℚ :=
      Sum.elim (fun r => if a.1 = r then 1 else 0) (fun l => V a l)
    obtain ⟨y,hy,hsub,hlt,heq⟩ := shrink A x hx count
    have hek (w : R × Z → ℚ) (r : R) : ∑ a, w a * A a (.inl r) = ∑ z, w (r,z) := by
      rw [Fintype.sum_prod_type, sum_comm]
      simp [A]
    have okay : ok y := by
      refine ⟨hy, fun r => ?_, fun l => ?_⟩
      · rw [← hek y, heq, hek, hx1]
      by_cases hl : l ∈ H
      · exact Or.inr ((heq (.inr ⟨l,hl⟩)).trans (limit l hl))
      have h : done x l := by by_contra hh; exact hl (mem_filter.mpr ⟨mem_univ _,hh⟩)
      exact Or.inl fun f hf => h f fun i => hsub _ (hf i)
    have small := Nat.find_min' init (show ∃ w, ok w ∧ (S w).card = (S y).card from
      ⟨y, okay, rfl⟩)
    exact (show (S y).card < (S x).card from hlt).not_ge (hmin.le.trans small)
  have pos (r : R) : ∃ z, 0 < x (r,z) := by
    by_contra! hn'
    have := sum_nonpos (s := univ) (fun z _ => hn' z)
    linarith [hx1 r]
  choose f hf using pos
  exact ⟨f,fun j => hdone j f hf⟩

open Filter Topology

private lemma rational_above (x : ℝ) :
    ∃ q : ℕ → ℚ, (∀ n, x < q n) ∧ Tendsto (fun n => (q n : ℝ)) atTop (𝓝 x) := by
  choose q hq using fun n : ℕ =>
    exists_rat_btwn (show x < x + 1 / ((n:ℝ) + 1) from lt_add_of_pos_right _ (by positivity))
  have h : Tendsto (fun n : ℕ => x + 1 / ((n:ℝ) + 1)) atTop (𝓝 x) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add x
  exact ⟨q, fun n => (hq n).1, tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds h (fun n => (hq n).1.le) (fun n => (hq n).2.le)⟩

/-- Approximate the probabilities from above, then normalize the list.
The normalizing denominators converge to one. -/
private lemma rational_probabilities [Nonempty Z] (p : Z → ℝ) (hp : ∀ z, 0 ≤ p z)
    (hn : ∑ z, p z = 1) :
    ∃ q : ℕ → Z → ℚ, (∀ n z, 0 < q n z) ∧ (∀ n, ∑ z, q n z = 1) ∧
      ∀ z, Tendsto (fun n => (q n z : ℝ)) atTop (𝓝 (p z)) := by
  choose a ha ht using fun z => rational_above (p z)
  have hpos (n : ℕ) (z : Z) : 0 < a z n :=
    (Rat.cast_pos (K := ℝ)).mp ((hp z).trans_lt (ha z n))
  let d (n : ℕ) := ∑ z, a z n
  have hd (n : ℕ) : 0 < d n := sum_pos (fun z _ => hpos n z) univ_nonempty
  have hlim : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 1) := by
    simp only [d, Rat.cast_sum]
    simpa only [hn] using tendsto_finsetSum univ (fun z _ => ht z)
  refine ⟨fun n z => a z n / d n, fun n z => div_pos (hpos n z) (hd n), ?_, ?_⟩
  · intro n
    rw [← sum_div]
    exact div_self (hd n).ne'
  intro z
  have hdiv := (ht z).div hlim (by norm_num : (1:ℝ) ≠ 0)
  rw [div_one] at hdiv
  simp only [Rat.cast_div]
  exact hdiv

section Nonempty
open scoped Classical
variable [Nonempty R] [Nonempty Z] [Nonempty C]

private def maxRowNorm (v : R → Z → C → ℝ) :=
  (univ : Finset (R × Z)).sup' univ_nonempty (fun a => ∑ j, |v a.1 a.2 j|)

private def discrepancy (v : R → Z → C → ℝ) (p : R → Z → ℝ) :=
  (univ : Finset (R → Z)).inf' univ_nonempty fun f =>
    (univ : Finset C).sup' univ_nonempty fun j =>
      |(∑ i, v i (f i) j) - ∑ i, ∑ z, p i z * v i z j|

private lemma rational_bound (v : R → Z → C → ℚ) (p : R → Z → ℚ)
    (hp : ∀ i z, 0 ≤ p i z) (hn : ∀ i, ∑ z, p i z = 1) :
    discrepancy (fun i z j => (v i z j : ℝ)) (fun i z => (p i z : ℝ)) ≤
      2 * maxRowNorm (fun i z j => (v i z j : ℝ)) := by
  classical
  let norm (a : R × Z) := ∑ j, |v a.1 a.2 j|
  obtain ⟨a,ha,hmax⟩ := exists_max_image univ norm univ_nonempty
  have hb : 0 ≤ norm a := sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨f,hf⟩ := rational_discrepancy v p hp hn hb fun i z => hmax (i,z) (mem_univ _)
  unfold discrepancy maxRowNorm
  apply le_trans (inf'_le _ (mem_univ f))
  refine sup'_le _ _ fun j _ => ?_
  have h := (Rat.cast_le (K := ℝ)).mpr (hf j)
  simp only [norm, Rat.cast_abs, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, Rat.cast_ofNat] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (le_sup' (fun w : R × Z => ∑ j, |(v w.1 w.2 j : ℝ)|) ha) (by norm_num))

/-- Continuity of the finite minimum of the maximum coordinate errors,
and of the largest norm on the right, extends the inequality to the reals. -/
theorem real_discrepancy_bound (v : R → Z → C → ℝ) (p : R → Z → ℝ)
    (hp : ∀ i z, 0 ≤ p i z) (hn : ∀ i, ∑ z, p i z = 1) :
    (univ : Finset (R → Z)).inf' univ_nonempty (fun f =>
      (univ : Finset C).sup' univ_nonempty fun j =>
        |(∑ i, v i (f i) j) - ∑ i, ∑ z, p i z * v i z j|) ≤
      2 * (univ : Finset (R × Z)).sup' univ_nonempty (fun a => ∑ j, |v a.1 a.2 j|) := by
  classical
  choose q hpos hsum hq using fun i => rational_probabilities (p i) (hp i) (hn i)
  choose a _ ha using fun i z j => rational_above (v i z j)
  let w (n : ℕ) (i : R) (z : Z) (j : C) := (a i z j n : ℝ)
  let b (n : ℕ) (i : R) (z : Z) := (q i n z : ℝ)
  have he : Tendsto (fun n => discrepancy (w n) (b n)) atTop (𝓝 (discrepancy v p)) := by
    unfold discrepancy
    refine Tendsto.finset_inf'_nhds_apply _ fun f _ =>
      Tendsto.finset_sup'_nhds_apply _ fun j _ => ?_
    exact ((tendsto_finsetSum univ fun i _ => ha i (f i) j).sub
      (tendsto_finsetSum univ fun i _ =>
        tendsto_finsetSum univ fun z _ => (hq i z).mul (ha i z j))).abs
  have hm : Tendsto (fun n => maxRowNorm (w n)) atTop (𝓝 (maxRowNorm v)) := by
    unfold maxRowNorm
    exact Tendsto.finset_sup'_nhds_apply _ fun u _ =>
      tendsto_finsetSum univ fun j _ => (ha u.1 u.2 j).abs
  exact le_of_tendsto_of_tendsto he (hm.const_mul 2) (Eventually.of_forall fun n =>
    rational_bound (fun i z j => a i z j n) (fun i z => q i n z)
      (fun i z => (hpos i n z).le) (fun i => hsum i n))

end Nonempty

theorem real_discrepancy (v : R → Z → C → ℝ) (p : R → Z → ℝ)
    (hp : ∀ i z, 0 ≤ p i z) (hn : ∀ i, ∑ z, p i z = 1)
    {B : ℝ} (hb : 0 ≤ B) (hv : ∀ i z, ∑ j, |v i z j| ≤ B) :
    ∃ f : R → Z, ∀ j, |(∑ i, v i (f i) j) - ∑ i, ∑ z, p i z * v i z j| ≤ 2 * B := by
  classical
  cases isEmpty_or_nonempty R with
  | inl _ => exact ⟨isEmptyElim,fun j => by simp; positivity⟩
  | inr hR =>
    have : Nonempty Z := by
      by_contra! h
      simpa using hn (Classical.choice hR)
    cases isEmpty_or_nonempty C with
    | inl _ => exact ⟨fun _ => Classical.choice this,fun j => isEmptyElim j⟩
    | inr _ =>
      let err (f : R → Z) (j : C) := |(∑ i, v i (f i) j) - ∑ i, ∑ z, p i z * v i z j|
      obtain ⟨f,_,he⟩ := exists_mem_eq_inf' (univ_nonempty (α := R → Z))
        (fun f => univ.sup' univ_nonempty (err f))
      have h := real_discrepancy_bound v p hp hn
      refine ⟨f, fun j => (le_sup' (err f) (mem_univ j)).trans (he.ge.trans (h.trans ?_))⟩
      exact mul_le_mul_of_nonneg_left (sup'_le _ _ (fun u _ => hv u.1 u.2)) (by norm_num)

end Maximal
