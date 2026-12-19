module

public import Maximal.Basic

@[expose] public section

/-! Explicit choices for the subdivision parameters. Constants in the final
exponent are intentionally generous. -/
noncomputable section
open Real
namespace Maximal

private lemma cap {x a : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) : a ≤ exp (a*x) :=
  le_trans (by nlinarith : a ≤ a*x+1) (add_one_le_exp _)

lemma parameters (k : ℕ) (hk : 1 ≤ k) (x : ℝ) (hx : 1 ≤ x) (hx' : log k ≤ x^2) :
    ∃ (D b T : ℕ) (η : ℝ), 2 ≤ b ∧ 2 ≤ b^(D*T) ∧ 0 < η ∧ η ≤ 1/4 ∧
      2 * (b:ℝ)^2 * log (2/η) ≤ T ∧ k * 4^D ≤ b^D ∧ 216^D * (2*η*√k) < 1 ∧
      100 * (log ((b^(D*T) : ℕ):ℝ))^2 / η ≤ √k * exp (2000*x) := by
  have hx0 : 0 < x := by linarith
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  let D := ⌈x⌉₊
  let m := ⌈exp x⌉₊
  let b := 4*m
  let L : ℝ := 4*216^D
  let η := 1 / (L * √k)
  let T := ⌈2 * (b:ℝ)^2 * log (2/η)⌉₊
  have hD : x ≤ D := Nat.le_ceil _
  have hD' : (D:ℝ) ≤ 2*x := by linarith [Nat.ceil_lt_add_one hx0.le]
  have hm : exp x ≤ m := Nat.le_ceil _
  have hem := add_one_le_exp x
  have hm' : (m:ℝ) ≤ 2*exp x := by linarith [Nat.ceil_lt_add_one (exp_pos x).le]
  have hm1 : 1 ≤ m := by exact_mod_cast (show (1:ℝ) ≤ m by linarith)
  have hb : 2 ≤ b := by unfold b; omega
  have hb8 : (b:ℝ) ≤ 8 * exp x := by unfold b; push_cast; linarith
  have hb' : (b:ℝ) ≤ exp (9*x) := by
    calc
      _ ≤ 8 * exp x := hb8
      _ ≤ exp (8*x) * exp x := mul_le_mul_of_nonneg_right (cap hx (by norm_num)) (exp_pos _).le
      _ = _ := by rw [← exp_add]; ring_nf
  have hL : 4 ≤ L := by
    unfold L
    linarith [show (1:ℝ) ≤ 216^D from one_le_pow₀ (by norm_num)]
  have hL0 : 0 < L := by linarith
  have hL' : L ≤ exp (436*x) := by
    calc
      _ ≤ exp (4*x) * (exp 216)^D := by
        unfold L
        exact mul_le_mul (cap hx (by norm_num)) (pow_le_pow_left₀ (by norm_num)
          (by linarith [add_one_le_exp 216]) _) (by positivity) (by positivity)
      _ ≤ _ := by rw [← exp_nat_mul, ← exp_add, exp_le_exp]; linarith
  have he : 0 < η := by unfold η; positivity
  have he' : η ≤ 1/4 := by
    unfold η
    exact one_div_le_one_div_of_le (by norm_num)
      (hL.trans (le_mul_of_one_le_right hL0.le (one_le_sqrt.mpr hk1)))
  have hl : 0 < log (2/η) := log_pos (by rw [lt_div_iff₀ he]; linarith)
  have hT : 2 * (b:ℝ)^2 * log (2/η) ≤ T := Nat.le_ceil _
  have hb0 : 0 < b := by omega
  have hT0 : 0 < T := by exact_mod_cast (show (0:ℝ) < T from lt_of_lt_of_le (by positivity) hT)
  have hD0 : 0 < D := by exact_mod_cast (hx0.trans_le hD)
  have hu : 2 ≤ b^(D*T) := hb.trans (Nat.le_self_pow (by positivity : D*T ≠ 0) b)
  refine ⟨D,b,T,η,hb,hu,he,he',hT,?_,?_,?_⟩
  · have hc : (k:ℝ) ≤ (m:ℝ)^D := by
      calc
        _ = exp (log k) := (exp_log hk0).symm
        _ ≤ exp ((D:ℝ)*x) := exp_le_exp.mpr (by nlinarith)
        _ ≤ _ := by rw [exp_nat_mul]; exact pow_le_pow_left₀ (exp_pos _).le hm D
    unfold b
    rw [mul_pow,mul_comm k]
    exact Nat.mul_le_mul_left _ (by exact_mod_cast hc)
  · have hq : 216^D * (2*η*√k) = 1/2 := by
      unfold η L
      have hsk := (sqrt_pos.mpr hk0).ne'
      field_simp
      ring
    linarith
  have hl' : log (2/η) ≤ 440*x^2 := by
    have el : log L ≤ 436*x := by simpa using log_le_log hL0 hL'
    have h2 : log 2 ≤ 2 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    have heq : log (2/η) = log 2 + (log L + log k / 2) := by
      unfold η
      rw [div_div_eq_mul_div, div_one, log_mul (by norm_num) (by positivity), log_mul hL0.ne'
        (by positivity),log_sqrt hk0.le]
    rw [heq]
    nlinarith
  -- Keep the polynomial factors until the last step, as in Section 5.
  have hT' : (T:ℝ) ≤ 56321 * exp (2*x) * x^2 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (b:ℝ)^2 * log (2/η))
    have h2 : 2 * (b:ℝ)^2 * log (2/η) ≤ 56320 * exp (2*x) * x^2 := by
      calc
        _ ≤ 2 * (8 * exp x)^2 * (440*x^2) := by gcongr
        _ = _ := by rw [two_mul x, exp_add]; ring
    have room := one_le_mul_of_one_le_of_one_le
      (one_le_exp (by positivity : 0 ≤ 2*x)) (one_le_pow₀ hx (n:=2))
    unfold T
    linarith
  have hlu : log ((b^(D*T):ℕ):ℝ) ≤ 1013778 * exp (2*x) * x^4 := by
    rw [Nat.cast_pow, log_pow, Nat.cast_mul]
    have hbl : 0 ≤ log b := log_nonneg (by exact_mod_cast hb0)
    have hbl' : log b ≤ 9*x := by
      simpa using log_le_log (by positivity) hb'
    calc
      _ ≤ 2*x * (56321 * exp (2*x) * x^2) * (9*x) := by gcongr
      _ = _ := by ring
  have hexp : log ((b^(D*T):ℕ):ℝ) ≤ exp (26*x) := by
    have c : (1013778:ℝ) ≤ exp (20*x) := by
      have a : (2:ℝ) ≤ exp x := by linarith [add_one_le_exp x]
      calc
        _ ≤ (2:ℝ)^20 := by norm_num
        _ ≤ (exp x)^20 := pow_le_pow_left₀ (by norm_num) a _
        _ = _ := by simpa using (exp_nat_mul x 20).symm
    calc
      _ ≤ 1013778 * exp (2*x) * x^4 := hlu
      _ ≤ exp (20*x) * exp (2*x) * (exp x)^4 := by
        have hxe : x ≤ exp x := by linarith [add_one_le_exp x]
        gcongr
      _ = _ := by rw [← exp_nat_mul, ← exp_add, ← exp_add]; push_cast; ring_nf
  have h0 : 0 ≤ log ((b^(D*T):ℕ):ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ b^(D*T) by omega))
  unfold η
  rw [div_div_eq_mul_div, div_one]
  calc
    _ ≤ exp (100*x) * exp (26*x)^2 * (exp (436*x)*√k) := by
      have := cap hx (show (0:ℝ) ≤ 100 by norm_num)
      gcongr
    _ = √k * exp (588*x) := by
      rw [mul_comm (exp (436*x)), ← mul_assoc, mul_comm _ (√k), mul_assoc]
      simp only [sq, ← exp_add]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (sqrt_nonneg _)

end Maximal
