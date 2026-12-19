module

public import Maximal.WindowAverage
public import Maximal.WindowLengths
public import Maximal.WindowChoice

@[expose] public section

/-! The same chosen subdivision must work for all incident rectangles.
Choose the rows against averaged columns, then choose the columns. -/

noncomputable section
open Finset
namespace Maximal
open Window

theorem host_windows {R C : Type} [Fintype R] [Fintype C]
    {u b T d : ℕ} {η M : ℝ} (A : Board u) (I : R → Finset (Fin u)) (J : C → Finset (Fin u))
    (w : R → C → ℝ) (hb : 2 ≤ b) (he : 0 < η) (he' : η < 1)
    (ht : 2 * (b : ℝ)^2 * Real.log (2/η) ≤ T) (hm : 0 < M)
    (hi : ∀ r, (I r).Nonempty ∧ b^(T+d) ∣ (I r).card)
    (hj : ∀ c, (J c).Nonempty ∧ b^(T+d) ∣ (J c).card)
    (hw : ∀ r c, 0 ≤ w r c)
    (hr : ∀ r, ∑ c, w r c * density A η (I r) (J c) ≤ M)
    (hc : ∀ c, ∑ r, w r c * density A η (I r) (J c) ≤ M) :
    ∃ (X : R → Fin b → Finset (Fin u)) (Y : C → Fin b → Finset (Fin u)) (h : R → C → ℝ),
      (∀ r, Subdivision T d (I r) (X r)) ∧ (∀ c, Subdivision T d (J c) (Y c)) ∧
      (∀ r c, 0 ≤ h r c) ∧ (∀ r c i j, density A η (X r i) (Y c j) ≤ h r c) ∧
      (∀ r, ∑ c, w r c * h r c ≤ 108 * M) ∧ (∀ c, ∑ r, w r c * h r c ≤ 108 * M) := by
  have hb' : 0 < b := by omega
  have ht' := depth_pos hb' he he' ht
  obtain ⟨h,hdom,hh⟩ := child_max A η hb'
  have hpos (X Y : Axis u) : 0 ≤ h X Y := by
    obtain ⟨i,j,hij⟩ := hh X Y
    exact he.le.trans ((density_range A he' _ _).1.trans hij.ge)
  let q (r : R) := pick b T (I r)
  let s (c : C) := pick b T (J c)
  let avg (r : R) (X : Axis u) (c : C) := ∑ Y, s c Y * (w r c * h X Y)
  have haves (r : R) (c : C) :
      ∑ X, q r X * avg r X c ≤ 3 * (w r c * density A η (I r) (J c)) := by
    calc
      _ = w r c * (∑ X, q r X * (∑ Y, s c Y * h X Y)) := by
        simp only [avg, mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ ≤ w r c * (3 * density A η (I r) (J c)) :=
        mul_le_mul_of_nonneg_left (average_bound hb' A he he' ht (hi r) (hj c) h hh) (hw _ _)
      _ = _ := by ring
  have hv (r : R) (X : Axis u) (c : C) : 0 ≤ avg r X c :=
    sum_nonneg fun Y _ => mul_nonneg (pick_nonneg _ _ _ _) (mul_nonneg (hw _ _) (hpos X Y))
  have hrs (r : R) : (∑ c, ∑ X, q r X * avg r X c) ≤ 3 * M := by
    apply (sum_le_sum (fun c (_ : c ∈ univ) => haves r c)).trans
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hr _) (by norm_num)
  have hcs (c : C) : (∑ r, ∑ X, q r X * avg r X c) ≤ 3 * M := by
    apply (sum_le_sum (fun r (_ : r ∈ univ) => haves r c)).trans
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hc _) (by norm_num)
  obtain ⟨x,hx,hxr,hxc⟩ := select_rows avg q (by positivity : 0 < 3*M) hv
    (fun _ _ => pick_nonneg _ _ _ _) (fun _ => pick_sum hb' ht' _) hrs hcs
  let v (c : C) (Y : Axis u) (r : R) := w r c * h (x r) Y
  obtain ⟨y,hy,hyc,hyr⟩ := select_rows v s (by positivity : 0 < 6*(3*M))
    (fun _ _ _ => mul_nonneg (hw _ _) (hpos _ _))
    (fun _ _ => pick_nonneg _ _ _ _) (fun _ => pick_sum hb' ht' _) hxc hxr
  refine ⟨fun r => cut b (x r), fun c => cut b (y c), fun r c => h (x r) (y c),
    fun r => pick_subdivision hb' (hi r).1 (hi r).2 (hx r),
    fun c => pick_subdivision hb' (hj c).1 (hj c).2 (hy c),
    fun _ _ => hpos _ _, fun _ _ => hdom _ _, fun r => ?_, fun c => ?_⟩
  · exact (hyr r).trans (by linarith)
  exact (hyc c).trans (by linarith)
end Maximal
