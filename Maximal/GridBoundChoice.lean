module

public import Maximal.WindowChoice

@[expose] public section

/-! One translation per row band, followed by one per column band.
This uses the simultaneous choice lemma, without a local lemma. -/
noncomputable section
open Finset
namespace Maximal.Bands

variable {m : ℕ}

theorem translation (hm : 0 < m) (cost : Fin m → Fin m → Fin m → Fin m → ℝ)
    (hpos : ∀ i j x y, 0 ≤ cost i j x y)
    (hr : ∀ i, (∑ j, ∑ x, ∑ y, cost i j x y) ≤ (m:ℝ)^2/8)
    (hc : ∀ j, (∑ i, ∑ x, ∑ y, cost i j x y) ≤ (m:ℝ)^2/8) :
    ∃ f g : Fin m → Fin m, ∀ i j, cost i j (f i) (g j) < 1 := by
  have hmr : (0:ℝ) < m := by positivity
  let w (i x j : Fin m) := ∑ y, cost i j x y
  let p (_ _ : Fin m) : ℝ := 1/m
  have hp (i : Fin m) : ∑ x, p i x = 1 := by simp [p, hmr.ne']
  have hw (i x j : Fin m) : 0 ≤ w i x j := sum_nonneg fun _ _ => hpos _ _ _ _
  have r (i : Fin m) : (∑ j, ∑ x, p i x * w i x j) ≤ m/8 := by
    simp only [w, p, ← mul_sum]
    apply (mul_le_mul_of_nonneg_left (hr i) (by positivity : (0:ℝ) ≤ 1/m)).trans
    field_simp; norm_num
  have c (j : Fin m) : (∑ i, ∑ x, p i x * w i x j) ≤ m/8 := by
    simp only [w, p, ← mul_sum]
    apply (mul_le_mul_of_nonneg_left (hc j) (by positivity : (0:ℝ) ≤ 1/m)).trans
    field_simp; norm_num
  obtain ⟨f,_,_,hf⟩ := select_rows w p (by positivity : (0:ℝ) < m/8)
    hw (fun _ _ => by unfold p; positivity) hp r c
  have ok (j : Fin m) : ∃ y, ∀ i, cost i j (f i) y < 1 := by
    by_contra! h
    have too_many : ∑ y, ∑ i, cost i j (f i) y ≥ (m:ℝ) := by
      calc
        _ ≥ ∑ _ : Fin m, (1:ℝ) := by
          apply sum_le_sum
          intro y _
          obtain ⟨i,hi⟩ := h y
          exact hi.trans (single_le_sum (f := fun i => cost i j (f i) y)
            (fun _ _ => hpos _ _ _ _) (mem_univ i))
        _ = _ := by simp
    rw [sum_comm] at too_many
    have hh := hf j
    unfold w at hh
    linarith
  choose g hg using ok
  exact ⟨f,g,fun i j => hg j i⟩

theorem strips {Z : Type} (hz : Finset Z) (axis : Z → Fin (2*m)) (hm : 0 < m)
    (h : (hz.card:ℝ) ≤ (m:ℝ)^3/8) :
    ∃ F : Fin m → Fin (2*m), StrictMono F ∧
      ∀ i, ((hz.filter (fun z => axis z = F i)).card : ℝ) ≤ (m:ℝ)^2/8 := by
  classical
  let size (i : Fin (2*m)) := ((hz.filter (fun z => axis z = i)).card : ℝ)
  let good := fun i => size i ≤ (m:ℝ)^2/8
  have ht : ∑ i, size i = hz.card := by
    have aux := card_eq_sum_card_fiberwise (s := hz) (f := axis) (t := univ)
      (by intro a _; exact mem_univ _)
    unfold size
    exact_mod_cast aux.symm
  have hsize : m ≤ #(univ.filter good) := by
    by_contra! hn
    let bad := univ.filter (fun i => ¬good i)
    have hbad : m < bad.card := by
      have hs : #(univ.filter good) + bad.card = 2*m := by
        simpa using card_filter_add_card_filter_not (s := univ) good
      omega
    have hcost : (m:ℝ)^3/8 < ∑ i, size i := by
      calc
        _ = (m:ℝ) * ((m:ℝ)^2/8) := by ring
        _ < bad.card * ((m:ℝ)^2/8) := by
          exact mul_lt_mul_of_pos_right (by exact_mod_cast hbad) (by positivity)
        _ = ∑ _ ∈ bad, (m:ℝ)^2/8 := by simp
        _ ≤ ∑ i ∈ bad, size i := sum_le_sum fun i hi => (not_le.mp (mem_filter.mp hi).2).le
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun _ _ _ => by unfold size; positivity)
    exact hcost.not_ge (ht.le.trans h)
  obtain ⟨S,hS,hcard⟩ := exists_subset_card_eq hsize
  refine ⟨S.orderEmbOfFin hcard, (S.orderEmbOfFin hcard).strictMono, fun i => ?_⟩
  exact (mem_filter.mp (hS (S.orderEmbOfFin_mem hcard i))).2

end Maximal.Bands
