module

public import Maximal.Typical
public import Maximal.Upper

@[expose] public section

/-! The exponent is log log of the growth constant divided by log of
the pattern length. The following estimates also apply to sequences
of individual patterns outside the exceptional sets. -/
noncomputable section
namespace Maximal
open Real Filter Finset
open scoped Topology

def C (k : ℕ) : ℝ := (univ : Finset (Pattern k)).sup' univ_nonempty FH
def S (k : ℕ) : ℝ := (univ : Finset (Pattern k)).sup' univ_nonempty SW

theorem max_upper :
    ∀ᶠ k : ℕ in atTop, max (C k) (S k) ≤ exp (√k * exp (2100 * √(log k))) := by
  filter_upwards [uniform_upper] with k hk
  exact max_le (sup'_le _ _ (fun P _ => (le_max_left _ _).trans (hk P)))
    (sup'_le _ _ (fun P _ => (le_max_right _ _).trans (hk P)))

lemma log_scale {k : ℕ} (hk : 0 < k) :
    log (typicalScale k) = log k / 2 - 34 * log 2 := by
  rw [typicalScale,log_div (by positivity) (by positivity),
    log_sqrt (by positivity),log_pow]
  norm_num

lemma exponent_estimate {v : ℕ → ℝ}
    (h : ∀ᶠ k : ℕ in atTop, typicalScale k < log (v k) ∧
      log (v k) ≤ √k * exp (2100 * √(log k))) :
    Tendsto (fun k : ℕ => log (log (v k)) / log k) atTop (𝓝 (1/2:ℝ)) := by
  have ht : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  rw [tendsto_order]
  constructor
  · intro a ha
    have ha' : 0 < 1/2-a := by linarith
    filter_upwards [eventually_ge_atTop 2, h, ht.eventually (eventually_gt_atTop 0),
      ht.eventually (eventually_gt_atTop ((34*log 2)/(1/2-a)))] with k hk hh hp hl
    have hk' : 0 < k := by omega
    have hu := log_le_log (show 0 < typicalScale k by unfold typicalScale; positivity) hh.1.le
    rw [log_scale hk'] at hu
    rw [lt_div_iff₀ hp]
    linarith [(div_lt_iff₀ ha').mp hl]
  · intro a ha
    have ha' : 0 < a-1/2 := by linarith
    filter_upwards [eventually_ge_atTop 2, h, ht.eventually (eventually_gt_atTop 0),
      ht.eventually (eventually_gt_atTop ((2100/(a-1/2))^2))] with k hk hh hp hl
    have hk' : 0 < k := by omega
    have hu := log_le_log ((show 0 < typicalScale k by unfold typicalScale; positivity).trans hh.1) hh.2
    rw [log_mul (by positivity) (by positivity), log_sqrt (by positivity), log_exp] at hu
    change 0 < log k at hp
    have hx : 2100/(a-1/2) < √(log k) := Real.lt_sqrt_of_sq_lt hl
    have hx' := mul_lt_mul_of_pos_right ((div_lt_iff₀ ha').mp hx) (sqrt_pos.mpr hp)
    rw [div_lt_iff₀ hp]
    nlinarith only [hu,hx',congrArg (fun t : ℝ => t*(a-1/2)) (sq_sqrt hp.le)]

/-- A deterministic expression of the typical statement. Sequences
which eventually stay out of the exceptional sets have the same exponent. -/
theorem typical_exponents (P : ∀ k, Pattern k)
    (h : ∀ᶠ k : ℕ in atTop, P k ∉ small k (typicalScale k)) :
    Tendsto (fun k : ℕ => log (log (FH (P k))) / log k) atTop (𝓝 (1/2:ℝ)) ∧
    Tendsto (fun k : ℕ => log (log (SW (P k))) / log k) atTop (𝓝 (1/2:ℝ)) := by
  have hp : ∀ᶠ k : ℕ in atTop, typicalScale k < min (log (FH (P k))) (log (SW (P k))) := by
    filter_upwards [h] with k hk
    exact lt_of_not_ge fun hn => hk (mem_filter.mpr ⟨mem_univ _,hn⟩)
  have pos (x : ℝ) (hx : 0 < log x) (hn : 0 ≤ x) : 0 < x := by
    rcases hn.eq_or_lt with h'|h'
    · simp [← h'] at hx
    exact h'
  have nn (k : ℕ) : 0 ≤ FH (P k) :=
    Real.sSup_nonneg (by rintro _ ⟨_,_,_,rfl⟩; positivity)
  have ns (k : ℕ) : 0 ≤ SW (P k) :=
    Real.sSup_nonneg (by rintro _ ⟨_,_,rfl⟩; positivity)
  constructor
  · apply exponent_estimate (v:=fun k => FH (P k))
    filter_upwards [hp, uniform_upper] with k hk hu
    have hlo := (lt_min_iff.mp hk).1
    refine ⟨hlo,?_⟩
    exact (log_le_log (pos _ (lt_of_le_of_lt (by unfold typicalScale; positivity) hlo)
      (nn k)) ((le_max_left _ _).trans (hu (P k)))).trans_eq (log_exp _)
  · apply exponent_estimate (v:=fun k => SW (P k))
    filter_upwards [hp, uniform_upper] with k hk hu
    have hlo := (lt_min_iff.mp hk).2
    exact ⟨hlo,(log_le_log (pos _ (lt_of_le_of_lt (by unfold typicalScale; positivity) hlo)
      (ns k)) ((le_max_right _ _).trans (hu (P k)))).trans_eq (log_exp _)⟩
end Maximal
