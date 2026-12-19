module

public import Maximal.GridRate

@[expose] public section

noncomputable section
namespace Maximal.Corner
open Real

lemma count_estimate {k r q s : ℕ} {β γ δ : ℝ}
    (heq : k = (1+r)*q+(s+1)) (hs : s ≤ r) (hk : 1 ≤ k)
    (hb : 0 < β) (hg : γ < 1) (he : γ = β+4*δ) (hd : 0 < δ)
    (hδ : 1/δ ≤ log k) (hc : 2/δ ≤ (k:ℝ)^γ) (ht : (k:ℝ)^γ ≤ δ * k)
    (hr : (k:ℝ)^γ / 2 ≤ r) (hr' : (r:ℝ)+1 ≤ (k:ℝ)^γ) :
    β * log k.factorial ≤ log ((r.factorial^q:ℕ):ℝ) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hl : 0 ≤ log k := log_nonneg (by exact_mod_cast hk)
  have hr0 : (0:ℝ) < r := lt_of_lt_of_le (by positivity) hr
  have hr1 : 1 ≤ r := by exact_mod_cast hr0
  have hmin : (γ-2*δ) * log k ≤ log r - 1 := by
    have h := log_le_log (by positivity) hr
    rw [log_div (by positivity) (by norm_num), log_rpow hk'] at h
    linarith [(div_le_iff₀ hd).mp hδ,
      log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hsum : (k:ℝ) = (1+r:ℝ)*q + ((s:ℝ)+1) := by exact_mod_cast heq
  have hq : (q:ℝ) ≤ δ*k := by
    have h1 := (div_le_iff₀ hd).mp hc
    have h2 : 1 ≤ δ * r := by nlinarith [mul_le_mul_of_nonneg_left hr hd.le]
    have h3 : (r:ℝ)*q ≤ k := by nlinarith [Nat.cast_nonneg (α := ℝ) s]
    have h4 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) q)
    linarith only [h4, mul_le_mul_of_nonneg_left h3 hd.le]
  have hqr : (1-2*δ) * k ≤ (q:ℝ)*r := by
    have hss : (s:ℝ) ≤ r := by exact_mod_cast hs
    linarith
  have hco : β ≤ (1-2*δ)*(γ-2*δ) := by nlinarith
  rw [Nat.cast_pow, Real.log_pow]
  calc
    _ ≤ β * ((k:ℝ) * log k) :=
      mul_le_mul_of_nonneg_left (log_factorial_upper _) hb.le
    _ ≤ (1-2*δ)*(γ-2*δ) * ((k:ℝ) * log k) :=
      mul_le_mul_of_nonneg_right hco (by positivity)
    _ = ((1-2*δ)*k) * ((γ-2*δ)*log k) := by ring
    _ ≤ ((q:ℝ)*r) * ((γ-2*δ)*log k) :=
      mul_le_mul_of_nonneg_right hqr (mul_nonneg (by linarith) hl)
    _ ≤ ((q:ℝ)*r) * (log r - 1) := mul_le_mul_of_nonneg_left hmin (by positivity)
    _ = (q:ℝ) * (r*(log r - 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (log_factorial_lower r hr1) (by positivity)

open Filter
open scoped Topology

/-- The interior of a full block has m−1 rows, where m is the integer
part of k^β. Each new block contributes the interior and one corner. -/
def interior (β : ℝ) (k : ℕ) := ⌊(k:ℝ)^β⌋₊ - 1

def blockNumber (β : ℝ) (k : ℕ) := (k-1)/(1+interior β k)

lemma interior_top {β : ℝ} (hb : 0 < β) : Tendsto (interior β) atTop atTop := by
  have hm := tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop hb).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  apply tendsto_atTop.2
  intro b
  filter_upwards [hm.eventually (eventually_ge_atTop (b+1))] with k hk
  change b+1 ≤ ⌊(k:ℝ)^β⌋₊ at hk
  unfold interior
  omega

lemma interior_bounds {β : ℝ} (hb : 0 < β) :
    ∀ᶠ k : ℕ in atTop, (interior β k : ℝ) + 1 ≤ (k:ℝ)^β ∧
      (k:ℝ)^β ≤ (interior β k : ℝ) + 2 := by
  filter_upwards [(interior_top hb).eventually (eventually_ge_atTop 1)] with k hk
  have eq : (interior β k:ℝ)+1 = ⌊(k:ℝ)^β⌋₊ := by
    unfold interior at hk ⊢
    exact_mod_cast (show ⌊(k:ℝ)^β⌋₊ - 1 + 1 = ⌊(k:ℝ)^β⌋₊ by omega)
  exact ⟨eq.le.trans (Nat.floor_le (by positivity)),by linarith [Nat.lt_floor_add_one ((k:ℝ)^β)]⟩

/-- Subtracting the two endpoint rows of a block changes the logarithm
of its size by o(1). -/
theorem log_interior {β : ℝ} (hb : 0 < β) :
    Tendsto (fun k : ℕ => log (interior β k) - β * log k) atTop (𝓝 0) := by
  have hp : Tendsto (fun k : ℕ => (k:ℝ)^β) atTop atTop :=
    (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
  have low := (tendsto_const_nhds (x:=(1:ℝ))).sub (hp.const_div_atTop 2)
  rw [sub_zero] at low
  have h : Tendsto (fun k : ℕ => (interior β k:ℝ)/(k:ℝ)^β) atTop (𝓝 1) := by
    apply low.squeeze' tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 1,interior_bounds hb] with k hk h
      rw [le_div_iff₀ (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity)]
      linarith [h.2]
    · filter_upwards [eventually_ge_atTop 1,interior_bounds hb] with k hk h
      rw [div_le_iff₀ (by positivity)]
      linarith [h.1]
  have hl := h.log one_ne_zero
  rw [log_one] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop 1,(interior_top hb).eventually (eventually_ge_atTop 1)]
    with k hk hr
  rw [log_div (by positivity) (by positivity),log_rpow (by positivity)]

/-- Only the corner rows and the last remainder are outside the interiors.
Their proportions are at most 1/m and m/k respectively. -/
theorem interior_fraction {β : ℝ} (hb : 0 < β) (hb' : β < 1) :
    Tendsto (fun k : ℕ => (blockNumber β k:ℝ) * interior β k / k) atTop (𝓝 1) := by
  have hm : Tendsto (fun k : ℕ => 1 + (interior β k:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (interior_top hb))
  have hpow : Tendsto (fun k : ℕ => (k:ℝ)^(1-β)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hb')).comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun k : ℕ => (k:ℝ)^β/k) atTop (𝓝 0) := by
    apply (hpow.const_div_atTop 1).congr'
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [rpow_sub (by positivity),rpow_one,one_div,inv_div]
  have low := ((tendsto_const_nhds (x:=(1:ℝ))).sub (hm.const_div_atTop 1)).sub hsmall
  rw [sub_zero,sub_zero] at low
  apply low.squeeze' tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1,interior_bounds hb] with k hk h
    let r := interior β k
    let q := blockNumber β k
    let s := (k-1)%(1+r)
    have he : k = (1+r)*q+(s+1) := by
      have hm := Nat.mod_add_div (k-1) (1+r)
      unfold s q blockNumber
      unfold r at *
      omega
    have hs : (s:ℝ)+1 ≤ 1 + (r:ℝ) := by
      have hs' : s < 1+r := Nat.mod_lt _ (by omega)
      exact_mod_cast hs'
    have he' : (k:ℝ) = (1+(r:ℝ))*q+((s:ℝ)+1) := by exact_mod_cast he
    have hq : (q:ℝ) ≤ 1/(1+(r:ℝ))*k := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α:=ℝ) s]
    change (r:ℝ)+1 ≤ (k:ℝ)^β ∧ _ at h
    change 1-1/(1+(r:ℝ))-(k:ℝ)^β/k ≤ (q:ℝ)*r/k
    rw [le_div_iff₀ (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity),sub_mul]
    linarith [h.1]
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have h : blockNumber β k * interior β k ≤ k := by
      unfold blockNumber
      exact (Nat.mul_le_mul_left _ (Nat.le_add_left _ 1)).trans
        ((Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _))
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast h

/-- Stirling's estimate in units of k log k. -/
theorem factorial_fraction :
    Tendsto (fun k : ℕ => (log k.factorial / k) / log k) atTop (𝓝 1) := by
  have hlog : Tendsto (fun k : ℕ => log k) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := (log_factorial_rate.div_atTop hlog).add_const 1
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [hlog.eventually (eventually_gt_atTop 0)] with k hk
  field_simp
  ring

/-- Stirling's estimate and the fraction of interior rows give the
logarithmic rate of the exact count ((m−1)!)^q for this fixed β. -/
theorem block_rate {β : ℝ} (hb : 0 < β) (hb' : β < 1) :
    Tendsto (fun k : ℕ =>
      log (((interior β k).factorial ^ blockNumber β k : ℕ):ℝ) / log k.factorial)
      atTop (𝓝 β) := by
  have hlog : Tendsto (fun k : ℕ => log k) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun k : ℕ =>
      (log (interior β k).factorial / interior β k) / log k) atTop (𝓝 β) := by
    have h := ((((log_factorial_rate.comp (interior_top hb)).add
      (log_interior hb)).div_atTop hlog).add_const β)
    rw [zero_add] at h
    apply h.congr'
    filter_upwards [hlog.eventually (eventually_gt_atTop 0)] with k hk
    simp only [Function.comp_apply]
    field_simp
    ring
  have h := ((interior_fraction hb hb').mul hr).div factorial_fraction one_ne_zero
  rw [one_mul,div_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1,hlog.eventually (eventually_gt_atTop 0),
    (interior_top hb).eventually (eventually_ge_atTop 1)] with k hk' hl hi
  rw [Pi.div_apply,Nat.cast_pow,log_pow]
  field_simp

end Maximal.Corner
