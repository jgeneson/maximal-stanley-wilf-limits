module

public import Maximal

@[expose] public section

/-! The conclusions of Theorems 1 and 2 and their consequences for the
maximum and for almost all patterns. -/
open Finset Real Filter
open scoped Topology Classical
namespace Maximal

variable {k n : ℕ}

/-- The increasing row map selects a subsequence. Reading its values
in order of their ranks gives the increasing column map. -/
theorem mem_avoid_iff (P : Pattern k) (Q : Pattern n) :
    Q ∈ avoid P n ↔
      ¬ ∃ r : Fin k → Fin n, StrictMono r ∧ ∀ i j, Q (r i) < Q (r j) ↔ P i < P j := by
  rw [avoid, mem_filter, and_iff_right (mem_univ _)]
  apply not_congr
  have entry (i j : Fin n) : (i,j) ∈ graph Q ↔ Q i = j := by simp [graph]
  simp only [Contains, entry]
  constructor
  · rintro ⟨r,c,hr,hc,matchCols⟩
    exact ⟨r,hr,fun i j => by rw [matchCols, matchCols, hc.lt_iff_lt]⟩
  · rintro ⟨r,hr,order⟩
    refine ⟨r, Q ∘ r ∘ P.symm, hr, ?_, by simp⟩
    intro i j hij
    exact (order _ _).mpr (by simpa using hij)

/-- The Stanley–Wilf limit is the least exponential base valid for every length. -/
theorem least_base (hk : 2 ≤ k) (P : Pattern k) :
    IsLeast {L : ℝ | ∀ n : ℕ, ((avoid P n).card : ℝ) ≤ L^n} (SW P) := by
  constructor
  · intro n
    by_cases hn : n = 0
    · subst n
      simpa [Pattern, Fintype.card_perm] using
        (Nat.cast_le (α := ℝ)).mpr (card_le_univ (avoid P 0))
    have h := SW_ge_count (P := P) hk (Nat.pos_of_ne_zero hn)
    exact (rpow_inv_natCast_pow (by positivity) hn).symm.le.trans
      (pow_le_pow_left₀ (by positivity) h n)
  · intro L h
    have hl : 0 ≤ L := by simpa using (Nat.cast_nonneg (α := ℝ) _).trans (h 1)
    apply le_of_tendsto (SW_limit hk P)
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (rpow_le_rpow (by positivity) (h n) (by positivity)).trans_eq
      (pow_rpow_inv_natCast hl hn.ne')

/-- If only the pattern length is known, one must use the maximum. -/
theorem least_uniform (hk : 2 ≤ k) :
    IsLeast {L : ℝ | ∀ P : Pattern k, ∀ n : ℕ, ((avoid P n).card : ℝ) ≤ L^n} (S k) := by
  constructor
  · intro P n
    exact ((least_base hk P).1 n).trans
      (pow_le_pow_left₀ (le_trans zero_le_one (SW_one hk P)) (le_sup' SW (mem_univ P)) n)
  · intro L h
    exact sup'_le _ _ fun P _ => (least_base hk P).2 (h P)

/-- The Füredi–Hajnal limit is the least coefficient valid for every order. -/
theorem least_slope (hk : 2 ≤ k) (P : Pattern k) :
    IsLeast {c : ℝ | ∀ n : ℕ, (extremal P n : ℝ) ≤ c*n} (FH P) := by
  constructor
  · intro n
    obtain ⟨A,ha,he⟩ := extremal_witness hk P n
    rw [← he]
    rcases n.eq_zero_or_pos with rfl|hn
    · have : A.card ≤ 0 := by simpa using card_le_univ A
      simp [Nat.eq_zero_of_le_zero this]
    · exact (div_le_iff₀ (by positivity)).mp (FH_ge_card hk ha)
  · intro c h
    apply le_of_tendsto (FH_limit hk P)
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_le_iff₀ (by positivity)).mpr (h n)

/-- Subsequence avoidance, least constants, convergence, the uniform upper
bound, maximal exponents, the typical lower bound, the
finite exceptional count and factorial exponents for all four counts. -/
theorem growth :
    (∀ k n : ℕ, ∀ P : Pattern k, ∀ Q : Pattern n,
      Q ∈ avoid P n ↔
        ¬ ∃ r : Fin k → Fin n, StrictMono r ∧ ∀ i j, Q (r i) < Q (r j) ↔ P i < P j) ∧
    (∀ k : ℕ, 2 ≤ k →
      IsLeast {L : ℝ | ∀ P : Pattern k, ∀ n : ℕ, ((avoid P n).card : ℝ) ≤ L^n} (S k)) ∧
    (∀ k : ℕ, 2 ≤ k → ∀ P : Pattern k,
      IsLeast {c : ℝ | ∀ n : ℕ, (extremal P n : ℝ) ≤ c*n} (FH P) ∧
      IsLeast {L : ℝ | ∀ n : ℕ, ((avoid P n).card : ℝ) ≤ L^n} (SW P)) ∧
    (∀ k : ℕ, 2 ≤ k → ∀ P : Pattern k,
      Tendsto (fun n : ℕ => (extremal P n : ℝ) / n) atTop (𝓝 (FH P)) ∧
      Tendsto (fun n : ℕ => ((avoid P n).card : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 (SW P))) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ᶠ k : ℕ in atTop, ∀ P : Pattern k,
      max (FH P) (SW P) ≤ exp (√k * exp (K * √(log k)))) ∧
    (Tendsto (fun k : ℕ => log (log (C k)) / log k) atTop (𝓝 (1/2 : ℝ)) ∧
      Tendsto (fun k : ℕ => log (log (S k)) / log k) atTop (𝓝 (1/2 : ℝ))) ∧
    (∃ a : ℝ, 0 < a ∧ ∀ᶠ k : ℕ in atTop,
      ((small k (a * √k)).card : ℝ) * 2^k ≤ k.factorial) ∧
    (∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, 2 ≤ k → ∀ t : ℝ, 1 ≤ t →
      ((small k t).card : ℝ) ≤ (B * t^2)^k) ∧
    (∀ α : ℝ, 0 < α → α < 1/2 →
      CountExponent (fun _ P => max (log (FH P)) (log (SW P))) α ∧
      CountExponent (fun _ P => log (FH P)) α ∧
      CountExponent (fun _ P => log (SW P)) α ∧
      CountExponent (fun _ P => min (log (FH P)) (log (SW P))) α) := by
  exact ⟨fun _ _ => mem_avoid_iff, fun _ => least_uniform,
    fun _ hk P => ⟨least_slope hk P, least_base hk P⟩,
    fun _ hk P => ⟨FH_limit hk P, SW_limit hk P⟩, theorem_one, maximal_exponents,
    typical, theorem_two.1, fun _ ha hb => factorial_exponents ha hb⟩

end Maximal
