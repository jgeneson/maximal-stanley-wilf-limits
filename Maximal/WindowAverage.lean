module

public import Maximal.WindowDepth

@[expose] public section

noncomputable section
open Finset
namespace Maximal.Window

variable {u b T d : ℕ} {I J : Axis u}

theorem depth_pos (hb : 0 < b) {η : ℝ} (he : 0 < η) (he' : η < 1)
    (ht : 2 * (b : ℝ)^2 * Real.log (2/η) ≤ T) : 0 < T := by
  have hp : 0 < Real.log (2/η) := Real.log_pos ((one_lt_div he).mpr (by linarith))
  have h : (0:ℝ) < T := lt_of_lt_of_le (by positivity) ht
  exact_mod_cast h

theorem average_id (b T : ℕ) (I J : Axis u) (h : Axis u → Axis u → ℝ) :
    (∑ X, pick b T I X * (∑ Y, pick b T J Y * h X Y))
     = (∑ i ∈ range T, ∑ j ∈ range T, pair b I J i j h) / (T:ℝ)^2 := by
  have e (K : Axis u) (f : Axis u → ℝ) :
      (∑ X, pick b T K X * f X) = (∑ i ∈ range T, E b K i f) / T := by
    simp only [pick, E, div_mul_eq_mul_div, sum_mul, ← sum_div]
    rw [sum_comm]
  rw [e]
  simp only [e]
  unfold pair E
  simp only [← mul_div_assoc, ← sum_div, mul_sum]
  have hp (i : ℕ) :
      (∑ X, ∑ j ∈ range T, ∑ Y, law b I i X * (law b J j Y * h X Y)) =
      ∑ j ∈ range T, ∑ X, ∑ Y, law b I i X * (law b J j Y * h X Y) := sum_comm
  simp only [hp, pow_two, div_eq_mul_inv, mul_inv, mul_assoc]

theorem average_bound (hb : 0 < b) (A : Board u) {η : ℝ} (he : 0 < η) (he' : η < 1)
    (ht : 2 * (b : ℝ)^2 * Real.log (2/η) ≤ T)
    (hi : I.Nonempty ∧ b^(T+d) ∣ I.card) (hj : J.Nonempty ∧ b^(T+d) ∣ J.card)
    (h : Axis u → Axis u → ℝ) (hh : ∀ X Y, ∃ i j, h X Y = density A η (cut b X i) (cut b Y j)) :
    (∑ X, pick b T I X * (∑ Y, pick b T J Y * h X Y)) ≤ 3 * density A η I J := by
  let p := density A η I J
  let F (i j : ℕ) := pair b I J i j (fun X Y => phi (density A η X Y))
  have hp : η ≤ p := (density_range A he' _ _).1
  have hpos : 0 < p := he.trans_le hp
  have ht' := depth_pos hb he he' ht
  have tb : 2 * (b:ℝ)^2 * (Real.log 2 * p - phi p) ≤ T * p := by
    have hlog : Real.log (2/p) ≤ Real.log (2/η) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) he hp)
    have a := (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2*(b:ℝ)^2)).trans ht
    rw [Real.log_div (by norm_num) hpos.ne'] at a
    unfold phi
    linarith only [mul_le_mul_of_nonneg_right a hpos.le]
  have bounds : ∀ i ≤ T, ∀ j ≤ T, phi p ≤ F i j ∧ F i j ≤ Real.log 2 * p :=
    fun _ hr _ hc => pair_bounds hb A he he' hi hj hr hc
  have gap := (bounds 0 (Nat.zero_le _) 0 (Nat.zero_le _))
  have telesc := (telescope ht' F (phi p) (Real.log 2 * p) bounds).trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (sub_nonneg.mpr (gap.1.trans gap.2)))
  rw [average_id, div_le_iff₀ (by positivity : 0 < (T:ℝ)^2)]
  calc
    _ ≤ ∑ i ∈ range T, ∑ j ∈ range T,
        (2*p + (b:ℝ)^2 * (F (i+1) (j+1) - F i j)) :=
      sum_le_sum fun i hri => sum_le_sum fun j hcj =>
        level_bound hb A he he' hi hj h hh (mem_range.mp hri) (mem_range.mp hcj)
    _ = T * ((T:ℝ) * (2*p)) + (b:ℝ)^2 *
      ∑ i ∈ range T, ∑ j ∈ range T, (F (i+1) (j+1) - F i j) := by
      simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
    _ ≤ 3 * p * (T:ℝ)^2 := by
      linarith only [mul_le_mul_of_nonneg_left telesc (sq_nonneg (b:ℝ)),
        mul_le_mul_of_nonneg_left tb (by positivity : 0 ≤ (T:ℝ))]

end Maximal.Window
