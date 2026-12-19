module

public import Maximal.LowerDensity
public import Maximal.TransferLimitsJoin

@[expose] public section

noncomputable section
open Finset
namespace Maximal.Lower
open scoped Classical

/-! Occupied cells and the logarithmic lower bound on both limits. -/
open Real
variable {k : ℕ} {P : Pattern k}

theorem density_lower {f g : Fin k → ℕ} (hf : Monotone f) (hg : Monotone g)
    {r s : ℕ} (hr : #(univ.image f) ≤ r) (hs : #(univ.image g) ≤ s) :
    (#(cells P f g):ℝ) / ((r:ℝ)+s) ≤ density P := by
  refine le_trans ?_ (ratio_le_density hf hg)
  unfold ratio
  by_cases hk : 0 < k
  · let i : Fin k := ⟨0,hk⟩
    have hpos : 0 < #(univ.image f) :=
      card_pos.mpr ⟨_,mem_image_of_mem _ (mem_univ i)⟩
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact_mod_cast Nat.add_le_add hr hs
  · have he : #(cells P f g) ≤ k := card_image_le.trans (by simp)
    rw [show #(cells P f g)=0 by omega]
    simp

theorem positive_fraction {f g : Fin k → ℕ} (hf : Monotone f) (hg : Monotone g)
    (hk : 2 ≤ k) {δ : ℝ} (hd : 0 ≤ δ)
    (hr : #(univ.image f) ≤ ⌊√(k:ℝ)⌋₊) (hs : #(univ.image g) ≤ ⌊√(k:ℝ)⌋₊)
    (hz : δ*k ≤ (#(cells P f g):ℝ)) :
    δ*√k/2 ≤ density P := by
  let m := ⌊√(k:ℝ)⌋₊
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hm : 1 ≤ m := Nat.le_floor (by simpa only [Nat.cast_one] using one_le_sqrt.mpr hk')
  have em : (m:ℝ) ≤ √k := Nat.floor_le (sqrt_nonneg _)
  refine le_trans ?_ (density_lower hf hg hr hs)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ hz
  change _ * ((m:ℝ)+m) ≤ _
  calc
    _ ≤ δ * √k / 2 * (√k + √k) := by gcongr
    _ = _ := by nlinarith [congrArg (fun x : ℝ => δ*x) (sq_sqrt (Nat.cast_nonneg k))]

/-- A grid attaining d(P) witnesses every strict lower bound on d(P).
The images of the labels count the nonempty row and column intervals. -/
theorem grid_of_density_gt {D : ℕ} (hk : 2 ≤ k) (hd : (D : ℝ) < density P) :
    ∃ f g : Fin k → ℕ, Monotone f ∧ Monotone g ∧
      D * (#(univ.image f) + #(univ.image g)) < #(cells P f g) := by
  obtain ⟨f,g,hf,hg,e⟩ := density_attained P
  refine ⟨f,g,hf,hg,?_⟩
  let i : Fin k := ⟨0,by omega⟩
  have hr : 0 < #(univ.image f) :=
    card_pos.mpr ⟨_,mem_image_of_mem _ (mem_univ i)⟩
  rw [e,ratio,lt_div_iff₀ (by positivity)] at hd
  exact_mod_cast hd

/-- The finite implication in Lemma 3, before choosing h in terms of c(P). -/
theorem FH_of_density_gt {h : ℕ} (hk : 2 ≤ k) (hh : 1 ≤ h)
    (hd : 2048 * (h : ℝ) < density P) : (2 : ℝ)^(5*h) ≤ FH P := by
  obtain ⟨f,g,hf,hg,hz⟩ := grid_of_density_gt (P := P) (D := 2048*h) hk (by exact_mod_cast hd)
  obtain ⟨A,ha,hc⟩ := dyadic hf hg hh hz
  refine le_trans ?_ (FH_ge_card hk ha)
  rw [le_div_iff₀ (by positivity)]
  push_cast
  rw [← pow_add, show 5*h + 6*h = 11*h by omega]
  exact_mod_cast hc

/-- The integer chosen at the end of Lemma 3 is the first h with 2^(5h) > c(P). -/
theorem density_FH_floor (P : Pattern k) (hk : 2 ≤ k) :
    density P ≤ 2048 * ((⌊logb 2 (FH P) / 5⌋₊ : ℝ) + 1) := by
  let h := ⌊logb 2 (FH P) / 5⌋₊ + 1
  have hc : 0 < FH P := zero_lt_one.trans_le (FH_one hk P)
  have hl : logb 2 (FH P) < ((5*h:ℕ) : ℝ) := by
    unfold h
    push_cast
    linarith [Nat.lt_floor_add_one (logb 2 (FH P) / 5)]
  have hp : FH P < (2:ℝ)^(5*h) := by
    simpa only [Real.rpow_natCast] using
      (Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ) < 2) hc).mp hl
  have hd : density P ≤ 2048 * (h:ℝ) := by
    by_contra! he
    exact hp.not_ge (FH_of_density_gt hk (by unfold h; omega) he)
  simpa [h] using hd

/-- Lemma 3 with an explicit absolute constant and natural logarithms. -/
theorem density_FH (P : Pattern k) (hk : 2 ≤ k) :
    density P ≤ 2048 * (1 + log (FH P)) := by
  have hc := log_nonneg (FH_one hk P)
  have h₂ : 0 < log 2 := by linarith [log_two_gt_d9]
  have hl : 0 ≤ logb 2 (FH P) / 5 := by unfold logb; positivity
  have hu : logb 2 (FH P) / 5 ≤ log (FH P) := by
    rw [logb,div_right_comm,div_le_iff₀ h₂]
    nlinarith [log_two_gt_d9]
  refine (density_FH_floor P hk).trans ?_
  linarith [(Nat.floor_le hl).trans hu]

theorem occupied_limits (P : Pattern k) (hk : 2 ≤ k) :
    density P ≤ 6144 * (1 + min (log (FH P)) (log (SW P))) := by
  have h := le_min (log_nonneg (FH_one hk P)) (log_nonneg (SW_one hk P))
  exact (density_le_log P hk).trans (mul_le_mul_of_nonneg_left
    (max_le (by linarith) (by linarith)) (by norm_num))

end Maximal.Lower
