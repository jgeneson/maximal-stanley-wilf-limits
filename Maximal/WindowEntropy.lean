module

public import Mathlib

@[expose] public section

noncomputable section
open Finset
namespace Maximal.Window

def phi (x : ℝ) := x * Real.log x

private theorem tangent {f g : ℝ} (hf : 0 < f) (hg : 0 < g) :
    phi f + (g-f) * (1 + Real.log f) ≤ phi g := by
  have cv : ConvexOn ℝ (Set.Ici 0) phi := Real.convexOn_mul_log
  have df : HasDerivAt phi (Real.log f + 1) f := Real.hasDerivAt_mul_log hf.ne'
  rcases lt_trichotomy f g with lt | eq | gt
  · have h := cv.le_slope_of_hasDerivAt hf.le hg.le lt df
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr lt)] at h
    linarith
  · simp [eq]
  · have h := cv.slope_le_of_hasDerivAt hg.le hf.le gt df
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr gt)] at h
    linarith

private theorem tilt {f g : ℝ} (hf : 0 < f) (hg : 0 < g) :
    g ≤ 2*f + (phi g - phi f - (g-f) * (1 + Real.log f)) := by
  have h := tangent (mul_pos (Real.exp_pos 1) hf) hg
  unfold phi at *
  rw [Real.log_mul (Real.exp_pos 1).ne' hf.ne', Real.log_exp] at h
  nlinarith [mul_le_mul_of_nonneg_right Real.exp_one_lt_d9.le hf.le]

theorem max_child {b : ℕ} {f : ℝ} (g : Fin b → Fin b → ℝ)
    (hf : 0 < f) (hg : ∀ i j, 0 < g i j)
    (hs : (∑ i, ∑ j, g i j) = (b : ℝ)^2*f) (i j : Fin b) :
    g i j ≤ 2*f + ((∑ p, ∑ q, phi (g p q)) - (b : ℝ)^2 * phi f) := by
  let D (p q : Fin b) := phi (g p q) - phi f - (g p q - f)*(1 + Real.log f)
  have hd (p q : Fin b) : 0 ≤ D p q := by
    unfold D
    linarith [tangent hf (hg p q)]
  have tot : ∑ p, ∑ q, D p q = (∑ p, ∑ q, phi (g p q)) - (b : ℝ)^2 * phi f := by
    simp only [D, sum_sub_distrib, ← sum_mul, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, hs]
    ring
  rw [← tot]
  exact (tilt hf (hg i j)).trans (add_le_add_right
    ((single_le_sum (f := D i) (fun q _ => hd _ q) (mem_univ j)).trans
      (single_le_sum (f := fun p => ∑ q, D p q)
        (fun p _ => sum_nonneg (fun q _ => hd _ q)) (mem_univ i))) _)

theorem phi_lower {f g : ℝ} (hf : 0 < f) (hg : 0 < g) :
    phi f + (g-f) * (1 + Real.log f) ≤ phi g := tangent hf hg

/-- The two squares of depths have the same interior. On deleting that
interior, each square has one edge of length T and another of length T−1. -/
theorem telescope {T : ℕ} (ht : 0 < T) (F : ℕ → ℕ → ℝ) (L U : ℝ)
    (hf : ∀ i ≤ T, ∀ j ≤ T, L ≤ F i j ∧ F i j ≤ U) :
    (∑ i ∈ range T, ∑ j ∈ range T, (F (i+1) (j+1) - F i j))
        ≤ (2*(T:ℝ)-1)*(U-L) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  let interior := ∑ i ∈ range n, ∑ j ∈ range n, F (i+1) (j+1)
  have upper :
      (∑ i ∈ range (n+1), ∑ j ∈ range (n+1), F (i+1) (j+1))
        = interior + (∑ i ∈ range n, F (i+1) (n+1)) +
          ∑ j ∈ range (n+1), F (n+1) (j+1) := by
    rw [sum_range_succ]
    congr 1
    simp only [sum_range_succ, sum_add_distrib, interior]
  have lower :
      (∑ i ∈ range (n+1), ∑ j ∈ range (n+1), F i j)
        = interior + (∑ i ∈ range n, F (i+1) 0) +
          ∑ j ∈ range (n+1), F 0 j := by
    rw [sum_range_succ']
    congr 1
    simp only [sum_range_succ', sum_add_distrib, interior]
  have side : (∑ i ∈ range n, (F (i+1) (n+1) - F (i+1) 0)) ≤ (n:ℝ)*(U-L) := by
    rw [← nsmul_eq_mul, ← card_range n, ← sum_const, card_range]
    exact sum_le_sum fun i hi => sub_le_sub
      (hf _ (Nat.succ_le_succ (mem_range.mp hi).le) _ le_rfl).2
      (hf _ (Nat.succ_le_succ (mem_range.mp hi).le) _ (Nat.zero_le _)).1
  have edge : (∑ j ∈ range (n+1), (F (n+1) (j+1) - F 0 j)) ≤ ((n+1:ℕ):ℝ)*(U-L) := by
    rw [← nsmul_eq_mul, ← card_range (n+1), ← sum_const, card_range]
    exact sum_le_sum fun j hj => sub_le_sub
      (hf _ le_rfl _ (mem_range.mp hj)).2
      (hf _ (Nat.zero_le _) _ (mem_range.mp hj).le).1
  simp only [sum_sub_distrib, upper, lower] at side edge ⊢
  push_cast at edge ⊢
  linarith

end Maximal.Window
