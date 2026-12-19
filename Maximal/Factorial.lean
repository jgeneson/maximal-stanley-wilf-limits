module

public import Maximal.Basic

@[expose] public section

noncomputable section
namespace Maximal
open Real

lemma log_factorial_lower (n : ℕ) (h : 1 ≤ n) :
    (n:ℝ)*(log n-1) ≤ log n.factorial := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    have ht := log_le_sub_one_of_pos (by positivity : 0 < ((n:ℝ)+1) / n)
    rw [log_div (by positivity) hp.ne'] at ht
    have hs : (n:ℝ) * (log ((n:ℝ)+1) - log n) ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_left ht hp.le
      rw [mul_sub (n:ℝ) (((n:ℝ)+1)/n), mul_div_cancel₀ _ hp.ne'] at hm
      linarith
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,log_mul (by positivity) (by positivity)]
    linarith

lemma log_factorial_upper (n : ℕ) :
    log n.factorial ≤ (n:ℝ) * log n := by
  have h : (n.factorial:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
  simpa only [log_pow] using log_le_log (by positivity) h

end Maximal
