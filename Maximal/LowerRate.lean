module

public import Maximal.LowerScatter
public import Maximal.Maxima

@[expose] public section

noncomputable section
open Finset
namespace Maximal.Lower
open scoped Classical

/-! The scattered example has the same logarithmic exponent as the maximum. -/

open Real Filter
open scoped Topology

lemma scattered_comparison {v w : ℕ → ℝ}
    (hup : ∀ᶠ n in atTop, 0 < v n ∧ v n ≤ w (2*n))
    (hw : Tendsto (fun k : ℕ => log (log (w k)) / log k) atTop (𝓝 (1/2:ℝ)))
    (hl : ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → ∀ᶠ n : ℕ in atTop, (2*n:ℝ)^(1/2-ε) ≤ log (v n)) :
    Tendsto (fun n : ℕ => log (log (v n)) / log (2*n)) atTop (𝓝 (1/2:ℝ)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    let ε := min (1/4:ℝ) ((1/2-a)/2)
    have hp : 0 < ε := lt_min (by norm_num) (by linarith)
    have hsmall : ε ≤ 1/2 := (min_le_left _ _).trans (by norm_num)
    have he : a < 1/2-ε := by
      have h : ε ≤ (1/2-a)/2 := min_le_right _ _
      linarith
    filter_upwards [eventually_ge_atTop 1, hl ε hp hsmall] with n hn hlo
    have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
    have h₂ : 0 < log (2*n) := log_pos (by linarith)
    have h₃ := log_le_log (by positivity) hlo
    rw [log_rpow (by positivity)] at h₃
    exact (lt_div_iff₀ h₂).mpr ((mul_lt_mul_of_pos_right he h₂).trans_le h₃)
  · intro a ha
    have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
      tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
    have he := (tendsto_order.mp (hw.comp ht)).2 a ha
    filter_upwards [he, hup, hl (1/2) (by norm_num) le_rfl,eventually_ge_atTop 1]
      with n he' hv hlo hn
    change log (log (w (2*n))) / ((↑(2*n:ℕ):ℝ).log) < a at he'
    push_cast at he'
    have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
    have h₂ : 0 < log (2*n) := log_pos (by linarith)
    have hv' := lt_of_lt_of_le (by positivity) hlo
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (log_le_log hv' (log_le_log hv.1 hv.2)) h₂.le) he'

theorem scattered_exponents (Q : ∀ n, Pattern n) (P : ∀ n, Pattern (2*n))
    (D : ℕ → ℕ)
    (hsub : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (D n : ℝ) ≤ (n:ℝ)^ε)
    (hmain : ∀ᶠ n : ℕ in atTop, 1 ≤ D n ∧ BoundedDifferences (Q n) (D n) ∧ onEven (Q n) (P n)) :
    Tendsto (fun n : ℕ => log (log (FH (P n))) / log (2*n)) atTop (𝓝 (1/2:ℝ)) ∧
    Tendsto (fun n : ℕ => log (log (SW (P n))) / log (2*n)) atTop (𝓝 (1/2:ℝ)) := by
  have hl (ε : ℝ) (hp : 0 < ε) (he : ε ≤ 1/2) : ∀ᶠ n : ℕ in atTop,
      (2*n:ℝ)^(1/2-ε) ≤ min (log (FH (P n))) (log (SW (P n))) := by
    filter_upwards [hsub ε hp,hmain,scattered hp he] with n hn hm hs
    exact hs _ _ _ hm.1 hn hm.2.1 hm.2.2
  constructor
  · apply scattered_comparison (v:=fun n => FH (P n)) (w:=C) _ maximal_exponents.1
    · intro ε hp he
      exact (hl ε hp he).mono fun _ h => (le_min_iff.mp h).1
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact ⟨zero_lt_one.trans_le (FH_one (by omega) _),FH_le_C _⟩
  · apply scattered_comparison (v:=fun n => SW (P n)) (w:=S) _ maximal_exponents.2
    · intro ε hp he
      exact (hl ε hp he).mono fun _ h => (le_min_iff.mp h).2
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact ⟨zero_lt_one.trans_le (SW_one (by omega) _),SW_le_S _⟩

/-- The logarithmic threshold of Cibulka and Kynčl satisfies the
subpolynomial hypothesis of `scattered_exponents`. -/
theorem scattered_threshold (D : ℕ → ℕ)
    (hD : ∀ᶠ n : ℕ in atTop,
      (D n : ℝ) < 4 * logb 2 n / logb 2 (logb 2 n)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (D n : ℝ) ≤ (n:ℝ)^ε := by
  intro ε he
  have h := tendsto_logb_atTop (show (1:ℝ) < 2 by norm_num)
  have hden := (h.comp (h.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).eventually
    (eventually_ge_atTop 1)
  have hlog := (isLittleO_log_rpow_atTop he).def (show (0:ℝ) < 1/8 by norm_num)
  filter_upwards [hD, hden, tendsto_natCast_atTop_atTop.eventually hlog]
    with n hn hd hn'
  change 1 ≤ logb 2 (logb 2 (n:ℝ)) at hd
  have hl : log (n:ℝ) ≤ 1/8 * (n:ℝ)^ε := by
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) ε)] at hn'
    exact (le_abs_self _).trans hn'
  refine hn.le.trans ((div_le_iff₀ (by linarith : 0 < logb 2 (logb 2 (n:ℝ)))).mpr ?_)
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hd)
  rw [logb, ← mul_div_assoc, div_le_iff₀ (by positivity : 0 < log 2)]
  nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ log 2 by linarith [log_two_gt_d9])
    (Real.rpow_nonneg (Nat.cast_nonneg n) ε)]

end Maximal.Lower
