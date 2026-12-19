module

public import Maximal.Factorial

@[expose] public section

/-! Probability of occupying the full square grid. An elementary remainder
bound gives exactly the part of Stirling's estimate used here. -/
noncomputable section
open Real Filter
open scoped Topology
namespace Maximal

lemma log_factorial_error (n : ℕ) (h : 1 ≤ n) :
    log n.factorial ≤ (n:ℝ)*(log n-1) + log n + 1 := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    have ht := log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ) / (n+1))
    rw [log_div hp.ne' (by positivity)] at ht
    have hm := mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ n+1 by positivity)
    rw [mul_sub ((n:ℝ)+1) ((n:ℝ)/(n+1)), mul_div_cancel₀ _ (by positivity)] at hm
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,log_mul (by positivity) (by positivity)]
    linarith

lemma log_factorial_rate :
    Tendsto (fun n : ℕ => log n.factorial / n - log n) atTop (𝓝 (-1:ℝ)) := by
  have hlog : Tendsto (fun n : ℕ => log n / (n:ℝ)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => 1 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu := (hlog.add hinv).sub (tendsto_const_nhds (x:=(1:ℝ)))
  rw [zero_add,zero_sub] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [le_sub_iff_add_le,le_div_iff₀ hp]
    linarith [log_factorial_lower n hn]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [sub_le_iff_le_add,div_le_iff₀ hp,add_mul,sub_mul,add_mul,div_mul_cancel₀ _ hp.ne',div_mul_cancel₀ _ hp.ne']
    linarith [log_factorial_error n hn]

theorem full_grid_log_probability :
    Tendsto (fun m : ℕ => log (((m.factorial : ℝ)^(2*m)) / ((m*m).factorial:ℝ)) /
      (m:ℝ)^2) atTop (𝓝 (-1:ℝ)) := by
  have hsq : Tendsto (fun m : ℕ => m*m) atTop atTop :=
    tendsto_atTop_mono' atTop (by
      filter_upwards [eventually_ge_atTop 1] with m hm
      exact Nat.le_mul_of_pos_left _ hm) tendsto_id
  have h := (log_factorial_rate.const_mul (2:ℝ)).sub (log_factorial_rate.comp hsq)
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  simp only [log_div (by positivity : (m.factorial:ℝ)^(2*m) ≠ 0)
    (by positivity : ((m*m).factorial:ℝ) ≠ 0),log_pow,Nat.cast_mul, Nat.cast_ofNat,
    log_mul hp.ne' hp.ne']
  field_simp
  ring
end Maximal
