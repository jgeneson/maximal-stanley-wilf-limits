module

public import Maximal.LowerCount

@[expose] public section

noncomputable section
open Finset
open scoped Classical

/-! Exceptional fraction and existence of patterns with simultaneously large limits. -/

namespace Maximal
open Real Filter
open scoped Classical

def typicalScale (k : ℕ) := Real.sqrt k / 2^34

lemma factorial_estimate (k : ℕ) :
    (k:ℝ)^k ≤ (3:ℝ)^k*(k.factorial:ℝ) := by
  have h := Real.pow_div_factorial_le_exp (k:ℝ) (by positivity) k
  rw [← mul_one (k:ℝ),Real.exp_nat_mul,mul_one] at h
  have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  exact (div_le_iff₀ (by positivity)).mp
    (h.trans (pow_le_pow_left₀ (by positivity) h3 _))

theorem typical_tail (k : ℕ) (hk : 2^68 ≤ k) :
    ((small k (typicalScale k)).card:ℝ) ≤ (1/2:ℝ)^k * k.factorial := by
  have he : (2:ℝ)^68 ≤ k := by exact_mod_cast hk
  have hs : 1 ≤ typicalScale k := by
    rw [typicalScale,le_div_iff₀ (by positivity),one_mul,Real.le_sqrt (by positivity)
      (by positivity),← pow_mul]
    exact he
  have eq : (2:ℝ)^64 * typicalScale k ^ 2 = (k:ℝ) / 16 := by
    rw [typicalScale,div_pow,Real.sq_sqrt (by positivity)]
    ring
  refine (small_bound (show 2 ≤ k by omega) hs).trans ?_
  rw [eq,div_pow]
  calc
    _ ≤ (3^k*(k.factorial:ℝ))/16^k := by gcongr;exact factorial_estimate _
    _ = ((3:ℝ)/16)^k * k.factorial := by rw [div_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) k) (by positivity)

theorem large_witness (k : ℕ) (hk : 2^68 ≤ k) :
    ∃ P : Pattern k, typicalScale k < min (log (FH P)) (log (SW P)) := by
  have hlt : #(small k (typicalScale k)) < #(univ : Finset (Pattern k)) := by
    have h := (typical_tail k hk).trans_lt
      (mul_lt_of_lt_one_left (by positivity) (pow_lt_one₀ (by norm_num) (by norm_num)
        (show k ≠ 0 by omega)))
    rw [card_univ,Fintype.card_perm,Fintype.card_fin]
    exact_mod_cast h
  obtain ⟨P,_,hn⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨P,lt_of_not_ge fun e => hn ?_⟩
  exact mem_filter.mpr ⟨mem_univ _,e⟩

theorem small_power_upper {α β : ℝ} (hα : 0 ≤ α) (hβ : 2*α < β) :
    ∀ᶠ k : ℕ in atTop, ((small k ((k:ℝ)^α)).card:ℝ) ≤ (k.factorial:ℝ)^β := by
  have ht : Tendsto (fun k : ℕ => Real.log (k:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,
    ht.eventually (eventually_ge_atTop ((64*log 2 + β*log 3)/(β-2*α)))] with k hk h
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  refine (small_bound hk (Real.one_le_rpow hk' hα)).trans ?_
  have est := Real.log_le_log (by positivity) (factorial_estimate k)
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at est
  have h₁ := (div_le_iff₀ (show 0 < β-2*α by linarith)).mp h
  have h₂ := mul_le_mul_of_nonneg_left h₁ kp.le
  have h₃ := mul_le_mul_of_nonneg_left est (show 0 ≤ β by linarith)
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    log_pow,log_mul (by positivity) (by positivity),log_pow,log_pow,log_rpow kp,
    log_rpow (by positivity)]
  push_cast
  nlinarith only [h₂,h₃]


theorem typical : ∃ a : ℝ, 0 < a ∧ ∀ᶠ k : ℕ in atTop,
    ((small k (a * Real.sqrt k)).card:ℝ)*2^k ≤ k.factorial := by
  refine ⟨1/2^34,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2^68)] with k hk
  rw [show (1:ℝ)/2^34 * Real.sqrt k = typicalScale k by unfold typicalScale;ring]
  refine (mul_le_mul_of_nonneg_right (typical_tail k hk) (by positivity)).trans_eq ?_
  rw [mul_right_comm,← mul_pow]
  norm_num

end Maximal
