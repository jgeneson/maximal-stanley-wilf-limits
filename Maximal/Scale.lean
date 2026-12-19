module

public import Maximal.LowerDensity

@[expose] public section

/-! The square-root estimate in Section 2, for any array of counts.
Use sqrt_sum_sq also on a single row of an equal subdivision. -/
noncomputable section
open Finset Real
namespace Maximal

/-- Give each row sum and each column sum the same weight. -/
def lineMean {r s : ℕ} (w : Fin r × Fin s → ℝ) : ℝ :=
  ((∑ i, ∑ j, w (i,j)) + ∑ j, ∑ i, w (i,j)) / ((r : ℝ) + s)

/-- Each cell contributes once to its row and once to its column. -/
theorem lineMean_eq {r s : ℕ} (w : Fin r × Fin s → ℝ) :
    lineMean w = 2 * (∑ x, w x) / ((r : ℝ) + s) := by
  unfold lineMean
  rw [sum_comm (f := fun j i => w (i,j)), Fintype.sum_prod_type, two_mul]

/-- The first two quantities in (2) average the r row sums and s column
sums together, first for indicators and then for square roots. -/
theorem grid_averages {r s : ℕ} (t : Fin r × Fin s → ℕ) :
    lineMean (fun x => if 0 < t x then 1 else 0) =
      2 * ((univ.filter fun x => 0 < t x).card : ℝ) / ((r : ℝ) + s) ∧
    lineMean (fun x => √(t x)) = 2 * (∑ x, √(t x)) / ((r : ℝ) + s) := by
  simp only [lineMean_eq, sum_boole, and_self]

namespace Lower

/-- For nondecreasing f and g, their images index the nonempty row and column
intervals. Count occupied cells in each grid row and each grid column. -/
def occupiedMean {k : ℕ} (P : Pattern k) (f g : Fin k → ℕ) : ℝ :=
  let S := cells P f g
  (((∑ i ∈ univ.image f, #(S.filter fun x => x.1 = i)) +
    (∑ j ∈ univ.image g, #(S.filter fun x => x.2 = j)) : ℕ) : ℝ) /
    ((#(univ.image f) : ℝ) + #(univ.image g))

theorem occupiedMean_eq {k : ℕ} (P : Pattern k) (f g : Fin k → ℕ) :
    occupiedMean P f g = 2 * ratio P f g := by
  have h₁ (x) (hx : x ∈ cells P f g) : x.1 ∈ univ.image f := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem _ (mem_univ i)
  have h₂ (x) (hx : x ∈ cells P f g) : x.2 ∈ univ.image g := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem _ (mem_univ (P i))
  simp only [occupiedMean, ratio, sum_card_fiberwise_eq_card_filter,
    filter_true_of_mem h₁, filter_true_of_mem h₂, ← two_mul, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]

/-- The largest mean over all interval partitions is twice d(P). -/
theorem max_occupiedMean {k : ℕ} (P : Pattern k) :
    IsGreatest {x : ℝ | ∃ f g : Fin k → ℕ,
      Monotone f ∧ Monotone g ∧ x = occupiedMean P f g} (2 * density P) := by
  constructor
  · obtain ⟨f,g,hf,hg,e⟩ := density_attained P
    exact ⟨f,g,hf,hg,by rw [occupiedMean_eq,e]⟩
  · rintro x ⟨f,g,hf,hg,rfl⟩
    rw [occupiedMean_eq]
    exact mul_le_mul_of_nonneg_left (ratio_le_density hf hg) (by norm_num)

end Lower

lemma sqrt_sum_sq {ι : Type} (s : Finset ι) (t : ι → ℕ) :
    (∑ i ∈ s, √(t i))^2 ≤ (s.card:ℝ) * ∑ i ∈ s, (t i:ℝ) := by
  simpa [Real.sq_sqrt] using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ))
    (fun i => √(t i))

lemma occupied_le_sqrt {ι : Type} (s : Finset ι) (t : ι → ℕ) :
    ((s.filter fun i => 0 < t i).card : ℝ) ≤ ∑ i ∈ s, √(t i) := by
  calc
    _ = ∑ _i ∈ s.filter (fun i => 0 < t i), (1:ℝ) := by simp
    _ ≤ ∑ i ∈ s.filter (fun i => 0 < t i), √(t i) := by
      refine sum_le_sum fun i hi => one_le_sqrt.mpr ?_
      exact_mod_cast (show 1 ≤ t i from (mem_filter.mp hi).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sqrt_nonneg _

theorem scale {r s k : ℕ} (t : Fin r × Fin s → ℕ) (hk : ∑ i, t i = k) :
    let z : ℝ := (univ.filter (fun i => 0 < t i)).card
    let w := ∑ i, √(t i)
    let n : ℝ := r+s
    2*z/n ≤ 2*w/n ∧ 2*w/n ≤ 2*√((r:ℝ)*s*k)/n ∧ 2*√((r:ℝ)*s*k)/n ≤ √k := by
  intro z w n
  have hn : 0 ≤ n := by unfold n; positivity
  have h := sqrt_sum_sq univ t
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul,
    ← Nat.cast_sum,hk] at h
  refine ⟨div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (occupied_le_sqrt univ t) (by norm_num)) hn,
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.le_sqrt_of_sq_le h) (by norm_num)) hn,?_⟩
  rcases hn.eq_or_lt with h0|h0
  · rw [← h0,div_zero]; positivity
  rw [div_le_iff₀ h0]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  unfold n
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sq_nonneg ((r:ℝ)-s))]

/-- Equality in (2). The two sums of squares below are the equality
conditions for Cauchy–Schwarz and the arithmetic-geometric mean bound.
Here x is the square root of the total number of points. -/
theorem scale_equality {ι : Type} {S : Finset ι} {r s : ℕ} {x : ℝ}
    (t : ι → ℕ) (hr : 0 < r) (hx : 0 < x) (hc : S.card = r*s)
    (ht : ∑ i ∈ S, (t i : ℝ) = x^2)
    (he : 2 * ((S.filter fun i => 0 < t i).card : ℝ) = x * ((r:ℝ)+s)) :
    (r:ℝ) = x ∧ (s:ℝ) = x ∧ ∀ i ∈ S, t i = 1 := by
  let a : ℝ := r+s
  have ha : 0 < a := by unfold a; positivity
  have hmean : x*a ≤ 2 * ∑ i ∈ S, √(t i) := by
    rw [← show 2 * ((S.filter fun i => 0 < t i).card : ℝ) = x*a from he]
    exact mul_le_mul_of_nonneg_left (occupied_le_sqrt S t) (by norm_num)
  let d (i : ι) := a * √(t i) - 2*x
  have hsum : (∑ i ∈ S, d i ^ 2) + (((r:ℝ)-s)*x)^2 ≤ 0 := by
    have hterm (i : ι) :
        d i ^ 2 = a^2 * (t i:ℝ) - 4*a*x * √(t i) + 4*x^2 := by
      unfold d
      rw [sub_sq, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    simp only [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, ht, sum_const,
      nsmul_eq_mul, hc, Nat.cast_mul]
    have h := mul_le_mul_of_nonneg_left hmean (show 0 ≤ 2*a*x by positivity)
    unfold a at h ⊢
    linarith
  have hn : 0 ≤ ∑ i ∈ S, d i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hz : ∑ i ∈ S, d i ^ 2 = 0 := by
    linarith [sq_nonneg (((r:ℝ)-s)*x)]
  have hrs : (r:ℝ) = s := by
    have h : ((r:ℝ)-s)*x = 0 := by
      by_contra hne
      linarith [sq_pos_of_ne_zero hne]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hx.ne')
  have hcell (i) (hi : i ∈ S) : a * √(t i) = 2*x := by
    have h : d i ^ 2 = 0 := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz i hi
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)
  have hall : S.filter (fun i => 0 < t i) = S := by
    apply filter_true_of_mem
    intro i hi
    by_contra! h
    have h' := hcell i hi
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, sqrt_zero, mul_zero] at h'
    linarith
  rw [hall, hc, Nat.cast_mul, ← hrs] at he
  have hrx : (r:ℝ) = x := by
    apply mul_left_cancel₀ (show (r:ℝ) ≠ 0 by positivity)
    linarith
  refine ⟨hrx, hrs.symm.trans hrx, fun i hi => ?_⟩
  have h := hcell i hi
  rw [show a = 2*x by unfold a; rw [← hrs, hrx, two_mul]] at h
  have e := (mul_eq_left₀ (by positivity : 2*x ≠ 0)).mp h
  have eq := Real.sq_sqrt (by positivity : (0:ℝ) ≤ t i)
  rw [e, one_pow] at eq
  exact_mod_cast eq.symm

lemma equal_row {j k : ℕ} (t : Fin j → ℕ) (h : j * ∑ i, t i = k) :
    (∑ i, √(t i))^2 ≤ (k:ℝ) := by
  have hh := sqrt_sum_sq univ t
  rw [card_univ,Fintype.card_fin,← Nat.cast_sum,← Nat.cast_mul,h] at hh
  exact hh

end Maximal
