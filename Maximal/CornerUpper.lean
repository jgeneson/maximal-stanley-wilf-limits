module

public import Maximal.Corner
public import Maximal.Upper

@[expose] public section

/-! Growth of a permutation obtained by identifying the corners of small blocks. -/
noncomputable section
namespace Maximal.Corner
open Real Finset

private lemma log_cap {x y t : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (ht : 0 ≤ t)
    (hy : log y ≤ t) : log x ≤ t := by
  rcases hx.eq_or_lt with rfl|hl
  · simpa using ht
  exact (log_le_log hl h).trans hy

private lemma log_pair {k : ℕ} (P : Pattern k) (hk : 1 ≤ k)
    {t D : ℝ} (hD : 1 ≤ D) (hP : Bound P D) (ht : 64 + 2 * log D ≤ t) :
    max (log (FH P)) (log (SW P)) ≤ t := by
  have ht' := log_nonneg hD
  have hpos : 0 < D := by linarith
  have hf : 0 ≤ FH P := by
    apply Real.sSup_nonneg
    rintro _ ⟨n,A,_,rfl⟩
    positivity
  have hs : 0 ≤ SW P := by
    apply Real.sSup_nonneg
    rintro _ ⟨n,_,rfl⟩
    positivity
  refine max_le (log_cap hf (FH_upper hk hpos.le hP) (by linarith) (by linarith))
    (log_cap hs (SW_upper D hD hP) (by linarith) ?_)
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow]
  push_cast
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

private lemma upper_budget {k n q : ℕ} {γ δ α : ℝ}
    (hk : 1 ≤ k) (hl : 1 ≤ log k) (hq : q+1 ≤ k)
    (hn' : (n:ℝ) ≤ 2 * (k:ℝ)^γ)
    (he : γ/2 + δ + δ = α) (hδ : 0 < δ) (hbig : 2000/δ ≤ √(log k))
    (hm : 128 ≤ (k:ℝ)^δ) (hlog : log k ≤ (1/8) * (k:ℝ)^α)
    (hpow : 128 ≤ (k:ℝ)^α) :
    64 + 2 * log (((q:ℝ)+1)*exp (√n * exp (2000 * √(log k)))) ≤ (k:ℝ)^α := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hs : √(n:ℝ) ≤ 2 * (k:ℝ)^(γ/2) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, hn'.trans ?_⟩
    rw [mul_pow, sq ((k:ℝ)^(γ/2)), ← rpow_add hk', show γ/2+γ/2 = γ by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hx : exp (2000 * √(log k)) ≤ (k:ℝ)^δ := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), log_exp, log_rpow hk']
    have h := (div_le_iff₀ hδ).mp hbig
    nlinarith only [mul_le_mul_of_nonneg_right h (sqrt_nonneg (log k)),
      congrArg (fun r : ℝ => r * δ) (sq_sqrt (show 0 ≤ log k by linarith))]
  have hsx : √n * exp (2000 * √(log k)) ≤ 1/8 * (k:ℝ)^α := by
    calc
      _ ≤ 2 * (k:ℝ)^(γ/2) * (k:ℝ)^δ :=
        mul_le_mul hs hx (by positivity) (by positivity)
      _ ≤ 1/8 * (k:ℝ)^α := by
        rw [← he, rpow_add hk', rpow_add hk']
        linarith only [show 0 ≤ (k:ℝ)^(γ/2) * (k:ℝ)^δ by positivity, mul_le_mul_of_nonneg_left hm
          (show 0 ≤ (k:ℝ)^(γ/2) * (k:ℝ)^δ by positivity)]
  have hq' : (q:ℝ)+1 ≤ k := by exact_mod_cast hq
  rw [log_mul (by positivity) (by positivity), log_exp]
  linarith [log_le_log (by positivity) hq']

theorem blocks {k r s q : ℕ} {α γ δ : ℝ}
    (heq : k = (1+r)*q+(s+1)) (hs : s ≤ r)
    (hk : 1 ≤ k) (hl : 1 ≤ log k) (hnk : 1+r+1 ≤ k)
    (hn' : ((1+r+1:ℕ):ℝ) ≤ 2 * (k:ℝ)^γ)
    (he : γ/2 + δ + δ = α) (hδ : 0 < δ) (hbig : 2000/δ ≤ √(log k))
    (hm : 128 ≤ (k:ℝ)^δ) (hlog : log k ≤ (1/8) * (k:ℝ)^α)
    (hpow : 128 ≤ (k:ℝ)^α) :
    ∃ S : Finset (Pattern k), S.card = r.factorial^q ∧
      ∀ P ∈ S, max (log (FH P)) (log (SW P)) ≤ (k:ℝ)^α := by
  let n := 1+r+1
  let C := exp (√n * exp (2000 * √(log k)))
  have hn : 1 ≤ n := by unfold n; omega
  have hw : ∀ P : Pattern n, Bound P C := by
    intro P
    refine matrix_upper P hn (one_le_sqrt.mpr hl) ?_
    rw [sq_sqrt (by linarith : 0 ≤ log k)]
    exact log_le_log (by positivity) (by exact_mod_cast hnk)
  obtain ⟨S,hS,hb⟩ := block_count heq hs hw
  refine ⟨S,hS,fun P hP => log_pair P hk ?_ (hb _ hP) ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) q])
      (Real.one_le_exp (by positivity))
  exact upper_budget hk hl (q := q) (by nlinarith) hn' he hδ hbig hm hlog hpow

end Maximal.Corner
