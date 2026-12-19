module

public import Maximal.CornerUpper
public import Maximal.CornerLower

@[expose] public section

/-! Lower bound on the number of patterns with both limits small. -/
noncomputable section
open Real Filter
namespace Maximal

private theorem power_eventually {a : ℝ} (h : 0 < a) (m : ℝ) :
    ∀ᶠ k : ℕ in atTop, m ≤ (k:ℝ)^a :=
  ((tendsto_rpow_atTop h).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop m)

/-- For a fixed block exponent β, the shared-corner construction has
exactly (r!)^q members and all of them meet the two growth constraints. -/
theorem block_family {α β : ℝ} (ha : 0 < α) (ha' : α < 1/2) (hb : 0 < β)
    (hb' : β < 2*α) :
    ∀ᶠ k : ℕ in atTop, ∃ S : Finset (Pattern k),
      S.card = (Corner.interior β k).factorial ^ Corner.blockNumber β k ∧
      ∀ P ∈ S, max (log (FH P)) (log (SW P)) ≤ (k:ℝ)^α := by
  let δ := (α-β/2)/2
  have hb1 : β < 1 := by linarith
  have hd : 0 < δ := by unfold δ; linarith
  have hd' : δ < 1/2 := by unfold δ; linarith
  have he : β/2+δ+δ=α := by unfold δ; ring
  have loggo : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have little : ∀ᶠ x : ℝ in atTop, ‖log x‖ ≤ (1/8) * ‖x^α‖ :=
    (isLittleO_log_rpow_atTop ha).def (by norm_num)
  filter_upwards [eventually_ge_atTop 1, loggo.eventually (eventually_ge_atTop 1),
    loggo.eventually (eventually_ge_atTop ((2000/δ)^2)),
    Corner.interior_bounds hb, power_eventually (sub_pos.mpr hb1) (1/δ),
    power_eventually hd 128, power_eventually ha 128,
    tendsto_natCast_atTop_atTop.eventually little] with k hk hl hbig hc htail hm hpow hw
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hlog : log k ≤ (1/8)*(k:ℝ)^α := by
    simpa only [norm_of_nonneg (show 0 ≤ log k by linarith),
      norm_of_nonneg (by positivity : 0 ≤ (k:ℝ)^α)] using hw
  have hbig' : 2000/δ ≤ √(log k) := by
    exact Real.le_sqrt_of_sq_le hbig
  have ht : (k:ℝ)^β ≤ δ * k := by
    have ht' := (div_le_iff₀ hd).mp htail
    have x := mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ (k:ℝ)^β)
    rw [mul_right_comm _ δ, ← rpow_add hk', sub_add_cancel, rpow_one] at x
    linarith
  let r := Corner.interior β k
  have hr' : (r:ℝ)+1 ≤ (k:ℝ)^β := hc.1
  have nsize : ((1+r+1:ℕ):ℝ) ≤ 2 * (k:ℝ)^β := by push_cast; linarith
  have hn : 1+r+1 ≤ k := by
    have : ((1+r+1:ℕ):ℝ) ≤ k := by
      nlinarith [mul_le_mul_of_nonneg_right hd'.le hk'.le]
    exact_mod_cast this
  let q := (k-1)/(1+r)
  let s := (k-1)%(1+r)
  have hs : s ≤ r := by
    have := Nat.mod_lt (k-1) (show 0 < 1+r by omega)
    unfold s
    omega
  have heq : k = (1+r)*q+(s+1) := by
    have h := Nat.mod_add_div (k-1) (1+r)
    unfold q s
    omega
  exact Corner.blocks heq hs hk hl hn nsize he hd hbig' hm hlog hpow

/-- For every exponent strictly below 2α there are at least that many
patterns on the log-factorial scale, even with both bounds imposed. -/
theorem block_lower {α β : ℝ} (ha : 0 < α) (ha' : α < 1/2) (hb : 0 < β)
    (hb' : β < 2*α) :
    ∀ᶠ k : ℕ in atTop, ∃ S : Finset (Pattern k), β * log k.factorial ≤ log S.card ∧
      ∀ P ∈ S, max (log (FH P)) (log (SW P)) ≤ (k:ℝ)^α := by
  obtain ⟨γ,hlo,hhi⟩ := exists_between hb'
  have hg := hb.trans hlo
  have hr := Corner.block_rate hg (show γ < 1 by linarith)
  filter_upwards [block_family ha ha' hg hhi, hr.eventually_const_le hlo,
    eventually_ge_atTop 2] with k hfamily hrate hk
  obtain ⟨S,hS,hsize⟩ := hfamily
  refine ⟨S, ?_, hsize⟩
  have hpos : 0 < log k.factorial := by
    have h := Nat.factorial_le hk
    norm_num at h
    exact log_pos (by exact_mod_cast (show 1 < k.factorial by omega))
  rw [hS]
  exact (le_div_iff₀ hpos).mp hrate

end Maximal
