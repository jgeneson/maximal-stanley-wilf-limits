module

public import Maximal.Blocks
public import Maximal.Typical

@[expose] public section

/-! The two inclusions used for the count work for any statistic lying
between the two logarithms, hence for either statistic or their extremes. -/
noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace Maximal

def below (F : ∀ k, Pattern k → ℝ) (α : ℝ) (k : ℕ) :=
  univ.filter fun P : Pattern k => F k P ≤ (k:ℝ)^α

def CountExponent (F : ∀ k, Pattern k → ℝ) (α : ℝ) : Prop :=
  Tendsto (fun k : ℕ => log (below F α k).card / log k.factorial) atTop (𝓝 (2*α))

lemma log_fac_pos {k : ℕ} (hk : 2 ≤ k) : 0 < log k.factorial := by
  have hh := Nat.factorial_le hk
  have h : 1 < k.factorial := by norm_num at hh; omega
  exact log_pos (by exact_mod_cast h)

/-- The upper estimate (B k^(2α))^k has logarithmic rate 2α. -/
theorem upper_count_rate (α : ℝ) {B : ℝ} (hB : 0 < B) :
    Tendsto (fun k : ℕ => log ((B*((k:ℝ)^α)^2)^k) / log k.factorial)
      atTop (𝓝 (2*α)) := by
  have hlog : Tendsto (fun k : ℕ => log k) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := ((hlog.const_div_atTop (log B)).add_const (2*α)).div
    Corner.factorial_fraction one_ne_zero
  rw [zero_add,div_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2,hlog.eventually (eventually_gt_atTop 0)] with k hk hl
  have hpos := log_fac_pos hk
  rw [Pi.div_apply,log_pow,log_mul hB.ne' (by positivity),log_pow,log_rpow (by positivity)]
  push_cast
  field_simp

theorem count_exponent {α : ℝ} (ha : 0 < α) (ha' : α < 1/2)
    (F : ∀ k, Pattern k → ℝ)
    (hlo : ∀ k P, min (log (FH P)) (log (SW P)) ≤ F k P)
    (hhi : ∀ k P, F k P ≤ max (log (FH P)) (log (SW P))) :
    CountExponent F α := by
  unfold CountExponent
  rw [tendsto_order]
  constructor
  · -- Every fixed β between 0 and 2α gives a lower bound of rate β.
    intro a h
    obtain ⟨β,hb,hb'⟩ := exists_between (max_lt h (by linarith : (0:ℝ) < 2*α))
    obtain ⟨hab,hb0⟩ := max_lt_iff.mp hb
    have hr := Corner.block_rate hb0 (show β < 1 by linarith)
    filter_upwards [block_family ha ha' hb0 hb',hr.eventually_const_lt hab,
      eventually_ge_atTop 2] with k hgood hrate hk
    obtain ⟨V,hv,hh⟩ := hgood
    have hsub : V ⊆ below F α k :=
      fun P hp => mem_filter.mpr ⟨mem_univ _,(hhi k P).trans (hh P hp)⟩
    rw [← hv] at hrate
    have hn : 0 < V.card := by rw [hv]; positivity
    exact hrate.trans_le (div_le_div_of_nonneg_right
      (log_le_log (by positivity) (by exact_mod_cast card_le_card hsub)) (log_fac_pos hk).le)
  · -- The union of the exceptional sets gives the upper bound.
    intro a h
    have hr := upper_count_rate α (show (0:ℝ) < 2^64 by positivity)
    filter_upwards [eventually_ge_atTop 2,(tendsto_order.mp hr).2 a h] with k hk hrate
    have hsub : below F α k ⊆ small k ((k:ℝ)^α) := by
      intro P hp
      exact mem_filter.mpr ⟨mem_univ _, (hlo k P).trans (mem_filter.mp hp).2⟩
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hle := small_bound hk (Real.one_le_rpow hk' ha.le)
    by_cases he : (below F α k).card = 0
    · rw [he,Nat.cast_zero,log_zero,zero_div]
      linarith
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (log_le_log (by positivity) ((Nat.cast_le.mpr (card_le_card hsub)).trans hle))
      (log_fac_pos hk).le) hrate

/-- Theorem 2, asymptotic counts for both limits together, each separately,
and the union of the two exceptional sets. -/
theorem factorial_exponents {α : ℝ} (ha : 0 < α) (ha' : α < 1/2) :
    CountExponent (fun _ P => max (log (FH P)) (log (SW P))) α ∧
    CountExponent (fun _ P => log (FH P)) α ∧
    CountExponent (fun _ P => log (SW P)) α ∧
    CountExponent (fun _ P => min (log (FH P)) (log (SW P))) α := by
  refine ⟨count_exponent ha ha' _ (fun _ _ => min_le_max) (fun _ _ => le_rfl),
    count_exponent ha ha' _ (fun _ _ => min_le_left _ _) (fun _ _ => le_max_left _ _),
    count_exponent ha ha' _ (fun _ _ => min_le_right _ _) (fun _ _ => le_max_right _ _),
    count_exponent ha ha' _ (fun _ _ => le_rfl) (fun _ _ => min_le_max)⟩

end Maximal
