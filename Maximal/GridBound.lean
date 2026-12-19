module

public import Maximal.GridBoundForce
public import Maximal.Upper

@[expose] public section

/-! On a full square grid the choices can be made in a host of order 4m².
This gives the stronger upper bound for these examples in Section 2. -/
noncomputable section
namespace Maximal
open Real

theorem grid_upper {m : ℕ} (h : 2 ≤ m) (P : Pattern (m*m)) (hf : Grid.Full P) :
    max (FH P) (SW P) ≤ exp (10^7 * (m : ℝ) * (log m)^2) := by
  have hm : 0 < m := by omega
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast h
  have hlog : log 2 ≤ log m := log_le_log (by norm_num) hm'
  have hn : 1 ≤ m*m := Nat.mul_pos hm hm
  let u := (2*m)*(2*m)
  let η : ℝ := 1/(128*m)
  let L : ℝ := 100 * (log u)^2 / η
  have hu : 2 ≤ u := by unfold u; nlinarith
  have he : 0 < η := by unfold η; positivity
  have he' : η ≤ 1/4 := by
    unfold η
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hh : ∀ n (A : Board n), ¬ Contains A P → (A.card:ℝ) ≤ exp L * n :=
    transfer hu he he' (Bands.forcing hm hf)
  have hl : log u = 2*(log 2 + log m) := by
    unfold u
    push_cast
    rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity)]
    ring
  have lb : L ≤ 204800 * m * (log m)^2 := by
    have hnon := Real.log_two_gt_d9
    have h1 : (log u)^2 ≤ 16 * (log m)^2 := by
      rw [hl]
      nlinarith
    calc
      L = (100 * (log u)^2) * (128 * m) := by unfold L η; rw [one_div, div_inv_eq_mul]
      _ ≤ (100 * (16 * (log m)^2)) * (128 * m) := by gcongr
      _ = _ := by ring
  have hx : (1:ℝ)/2 ≤ m * (log m)^2 := by
    have h1 : (1:ℝ)/4 ≤ (log m)^2 := by nlinarith [Real.log_two_gt_d9]
    nlinarith
  have h2 : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  refine max_le ((FH_upper hn (exp_pos _).le hh).trans (exp_le_exp.mpr (by linarith)))
    ((SW_upper _ (one_le_exp (by unfold L; positivity)) hh).trans ?_)
  calc
    _ ≤ exp 1 ^ 64 * exp L ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h2 64) (by positivity)
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, exp_le_exp]
      push_cast
      linarith
end Maximal
