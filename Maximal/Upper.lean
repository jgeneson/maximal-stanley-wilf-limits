module

public import Maximal.Force
public import Maximal.Window
public import Maximal.Parameters
public import Maximal.TransferUpper

@[expose] public section

/-! The uniform upper bound. All growth constants refer to actual avoiding
boards and permutations. No transfer or selection hypotheses are needed. -/
noncomputable section
namespace Maximal
open Real Filter

variable {k : ℕ}

theorem matrix_upper (P : Pattern k) (hk : 1 ≤ k) {x : ℝ} (hx : 1 ≤ x) (hl : log k ≤ x^2) :
    ∀ n (A : Board n), ¬ Contains A P → (A.card:ℝ) ≤ exp (√k * exp (2000*x))*n := by
  obtain ⟨D,b,T,η,hb,hu,he,he',ht,hs,hf,hg⟩ := parameters k hk x hx hl
  have hforce := force_of_budgets P hk hb he (by linarith) ht hs hf
  intro n A ha
  exact (transfer hu he he' hforce n A ha).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hg) (Nat.cast_nonneg _))

theorem FH_upper {P : Pattern k} (hk : 1 ≤ k) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ n (A : Board n), ¬ Contains A P → (A.card:ℝ) ≤ C*n) :
    FH P ≤ C := by
  apply csSup_le
  · refine ⟨_,0,∅,?_,rfl⟩
    rintro ⟨r,_,_,_,_⟩
    exact Fin.elim0 (r ⟨0,hk⟩)
  rintro _ ⟨n,A,ha,rfl⟩
  rcases n.eq_zero_or_pos with rfl|hn
  · simpa using hc
  exact (div_le_iff₀ (by positivity)).mpr (h _ _ ha)

theorem both_upper (P : Pattern k) (hk : 1 ≤ k) {x : ℝ} (hx : 1 ≤ x) (hl : log k ≤ x^2) :
    max (FH P) (SW P) ≤ exp (√k * exp (2100*x)) := by
  have h := matrix_upper P hk hx hl
  have hk' : (1:ℝ) ≤ √k := one_le_sqrt.mpr (by exact_mod_cast hk)
  have he : 1 ≤ exp (2000*x) := one_le_exp (by linarith)
  have ht : 1 ≤ √k * exp (2000*x) := by nlinarith
  refine max_le ((FH_upper hk (by positivity) h).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (sqrt_nonneg _)))) ?_
  refine (SW_upper _ (one_le_exp (by linarith)) h).trans ?_
  calc
    _ ≤ exp 1 ^ 64 * exp (√k * exp (2000*x))^2 := by
      have h2 : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
      gcongr
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, exp_le_exp,
        show 2100*x=2000*x+100*x by ring,exp_add,← mul_assoc]
      push_cast
      nlinarith [add_one_le_exp (100*x)]

/-- Theorem 1 with an explicit choice of the absolute constant. -/
theorem uniform_upper :
    ∀ᶠ k : ℕ in atTop, ∀ P : Pattern k,
      max (FH P) (SW P) ≤ exp (√k * exp (2100 * √(log k))) := by
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)]
    with k hk h P
  change (1:ℝ) ≤ log k at h
  exact both_upper P hk (one_le_sqrt.mpr h) (sq_sqrt (by linarith : 0 ≤ log k)).symm.le

end Maximal
