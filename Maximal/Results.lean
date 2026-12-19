module

public import Maximal.Maxima
public import Maximal.Counting
public import Maximal.TransferLimits
public import Maximal.GridRate
public import Maximal.Grid

@[expose] public section

/-! Main results, with the quantitative constants hidden as in the paper.
For proofs see Upper, LowerCount, Counting, Typical and Maxima. -/
noncomputable section
open Real Filter Finset
open scoped Topology Classical
namespace Maximal

/-- Theorem 1. A common bound for every forbidden pattern of a given length. -/
theorem theorem_one :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ k : ℕ in atTop, ∀ P : Pattern k,
      max (FH P) (SW P) ≤ exp (√k * exp (K * √(log k))) :=
  ⟨2100, by norm_num, uniform_upper⟩

/-- Theorem 2. The finite upper bound uses the union of the exceptional sets.
The limiting count below uses their intersection. -/
theorem theorem_two :
    (∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, 2 ≤ k → ∀ t : ℝ, 1 ≤ t →
      ((small k t).card:ℝ) ≤ (B*t^2)^k) ∧
    (∀ α : ℝ, 0 < α → α < 1/2 →
      Tendsto (fun k : ℕ =>
        log ((univ.filter fun P : Pattern k =>
          max (log (FH P)) (log (SW P)) ≤ (k:ℝ)^α).card:ℝ) / log k.factorial)
        atTop (𝓝 (2*α))) :=
  ⟨⟨2^64,by positivity,fun _ hk _ ht => small_bound hk ht⟩,
    fun _ ha ha' => (factorial_exponents ha ha').1⟩

/-- The probability of filling every cell of the equal square grid is
exp(-k + o(k)) for k = m². -/
theorem full_grid_rate :
    Tendsto (fun m : ℕ =>
      log (((Grid.allFull m).card:ℝ) / ((m*m).factorial:ℝ)) / (m:ℝ)^2)
      atTop (𝓝 (-1:ℝ)) := by
  simpa only [Grid.full_count, Nat.cast_pow] using full_grid_log_probability

end Maximal
