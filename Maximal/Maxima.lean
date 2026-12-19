module

public import Maximal.Exponent
public import Maximal.TransferLimitsJoin

@[expose] public section

/-! The logarithms of the two maxima, and the comparison with a single
nonexceptional permutation. The latter holds simultaneously for both limits. -/
noncomputable section
namespace Maximal
open Real Filter Finset
open scoped Topology

lemma FH_le_C {k : ℕ} (P : Pattern k) : FH P ≤ C k := le_sup' FH (mem_univ P)
lemma SW_le_S {k : ℕ} (P : Pattern k) : SW P ≤ S k := le_sup' SW (mem_univ P)

lemma maximum_bounds :
    ∀ᶠ k : ℕ in atTop, typicalScale k < min (log (C k)) (log (S k)) ∧
      max (log (C k)) (log (S k)) ≤ √k * exp (2100 * √(log k)) := by
  filter_upwards [eventually_ge_atTop (2^68),max_upper] with k hk hu
  have hk' : 2 ≤ k := by omega
  obtain ⟨P,hh⟩ := large_witness k hk
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hh
  have hf := zero_lt_one.trans_le (FH_one hk' P)
  have hs := zero_lt_one.trans_le (SW_one hk' P)
  constructor
  · exact lt_min (ha.trans_le (log_le_log hf (FH_le_C P)))
      (hb.trans_le (log_le_log hs (SW_le_S P)))
  · exact max_le
      ((log_le_log (hf.trans_le (FH_le_C P)) ((le_max_left _ _).trans hu)).trans_eq (log_exp _))
      ((log_le_log (hs.trans_le (SW_le_S P)) ((le_max_right _ _).trans hu)).trans_eq (log_exp _))

/-- Log C and log S are both k to the power 1/2 + o(1). -/
theorem maximal_exponents :
    Tendsto (fun k : ℕ => log (log (C k)) / log k) atTop (𝓝 (1/2:ℝ)) ∧
    Tendsto (fun k : ℕ => log (log (S k)) / log k) atTop (𝓝 (1/2:ℝ)) := by
  constructor
  · apply exponent_estimate (v:=C)
    filter_upwards [maximum_bounds] with k h
    exact ⟨(lt_min_iff.mp h.1).1,(max_le_iff.mp h.2).1⟩
  · apply exponent_estimate (v:=S)
    filter_upwards [maximum_bounds] with k h
    exact ⟨(lt_min_iff.mp h.1).2,(max_le_iff.mp h.2).2⟩

theorem comparison :
    ∀ᶠ k : ℕ in atTop, ∀ P : Pattern k, P ∉ small k (typicalScale k) →
      max (log (C k)) (log (S k)) ≤
        exp (2200 * √(log k)) * min (log (FH P)) (log (SW P)) := by
  filter_upwards [maximum_bounds,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)]
    with k h hl P hp
  have hh : typicalScale k < min (log (FH P)) (log (SW P)) :=
    lt_of_not_ge fun hn => hp (mem_filter.mpr ⟨mem_univ _,hn⟩)
  have he : (2:ℝ)^34 ≤ exp (100 * √(log k)) := by
    have hx : 1 ≤ √(log k) := one_le_sqrt.mpr hl
    have e : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    refine (pow_le_pow_left₀ (by norm_num) e 34).trans ?_
    rw [← exp_nat_mul, exp_le_exp]
    push_cast
    linarith
  refine h.2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hh.le (exp_pos _).le))
  rw [show 2200 * √(log k) = 2100 * √(log k) + 100 * √(log k) by ring,exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (exp_pos _).le) (by unfold typicalScale; positivity))
  unfold typicalScale
  exact le_of_eq (by ring)

end Maximal
