module

public import Maximal.Split

@[expose] public section

/-! The same proof works for the row order and for the column order.
A cell is a set of points, indexed by the row of the point in the pattern. -/
noncomputable section
open Finset
namespace Maximal

variable {k b : ℕ} {R C : Type} [DecidableEq R] [DecidableEq C]
  (f : Fin k → R) (g : Fin k → C)

def cell (r : R) (c : C) := (fibre f r).filter fun i => g i = c
def wt (r : R) (c : C) := Real.sqrt ((cell f g r c).card : ℝ)

lemma cell_flip (r : R) (c : C) : cell g f c r = cell f g r c := by
  ext i
  simp [cell, and_comm]

lemma wt_flip (r : R) (c : C) : wt g f c r = wt f g r c := by
  unfold wt
  rw [cell_flip]

lemma wt_nonneg (r : R) (c : C) : 0 ≤ wt f g r c := Real.sqrt_nonneg _

def mass (h : R → C → ℝ) (i : Fin k) :=
  h (f i) (g i) / wt f g (f i) (g i)

lemma point_le_wt (i : Fin k) : 1 ≤ wt f g (f i) (g i) := by
  have h : 1 ≤ (cell f g (f i) (g i)).card :=
    card_pos.mpr ⟨i,by simp [cell]⟩
  exact Real.one_le_sqrt.mpr (by exact_mod_cast h)

lemma mass_sum [Fintype C] (h : R → C → ℝ) (r : R) :
    ∑ i ∈ fibre f r, mass f g h i = ∑ c, wt f g r c * h r c := by
  rw [← sum_fiberwise (fibre f r) g (mass f g h)]
  refine sum_congr rfl fun c _ => ?_
  change ∑ i ∈ cell f g r c, mass f g h i = _
  have eq : ∑ i ∈ cell f g r c, mass f g h i =
      ∑ _i ∈ cell f g r c, h r c / wt f g r c := by
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hi,hj⟩ := mem_filter.mp hi
    rw [mass, inFibre.mp hi, hj]
  rw [eq, sum_const, nsmul_eq_mul]
  have hw : wt f g r c ^ 2 = ((cell f g r c).card : ℝ) := Real.sq_sqrt (by positivity)
  rw [← hw]
  by_cases hz : wt f g r c = 0
  · simp [hz]
  field_simp

lemma mass_point (h : R → C → ℝ) (i : Fin k) :
    wt f g (f i) (g i) * h (f i) (g i) * mass f g h i = h (f i) (g i)^2 := by
  have hn := (zero_lt_one.trans_le (point_le_wt f g i)).ne'
  unfold mass
  field_simp

variable (a d : Fin k → Fin b)
lemma cell_sub (r : R) (i : Fin b) (c : C) (j : Fin b) :
    cell (splitAt f a) (splitAt g d) (r,i) (c,j) ⊆ cell f g r c := by
  intro x hx
  simp only [cell, mem_filter, inFibre, splitAt, Prod.mk.injEq] at *
  exact ⟨hx.1.1,hx.2.1⟩

lemma child_identity (h : R → C → ℝ) (r : R) (i : Fin b) (c : C) (j : Fin b) :
    (wt (splitAt f a) (splitAt g d) (r,i) (c,j) * h r c)^2 =
      (wt f g r c * h r c) *
      ∑ x ∈ cell (splitAt f a) (splitAt g d) (r,i) (c,j), mass f g h x := by
  rw [mul_pow, wt, Real.sq_sqrt (by positivity), mul_sum, ← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro x hx
  obtain ⟨hr,hc⟩ := mem_filter.mp (cell_sub f g a d r i c j hx)
  rw [← inFibre.mp hr, ← hc]
  exact (mass_point f g h x).symm

end Maximal
