module

public import Mathlib

@[expose] public section

/-! Independent statement for Palomar. This file is checked separately.
A board is the set of ones of a square zero-one matrix. Strictly increasing
maps select rows and columns, allowing extra ones in the submatrix. -/
noncomputable section
open Finset
namespace Maximal

/-- A permutation of length k, with positions and values numbered from zero. -/
abbrev Pattern (k : ℕ) := Equiv.Perm (Fin k)

/-- The set of positions of the ones in an n by n zero-one matrix. -/
abbrev Board (n : ℕ) := Finset (Fin n × Fin n)

variable {k n : ℕ}

/-- Some k rows and k columns in increasing order have ones at every position of P. -/
def Contains (A : Board n) (P : Pattern k) : Prop :=
  ∃ r c : Fin k → Fin n, StrictMono r ∧ StrictMono c ∧ ∀ i, (r i, c (P i)) ∈ A

/-- The permutation matrix with a one at (i, P i) for each i. -/
def graph (P : Pattern k) : Board k :=
  univ.image fun i => (i, P i)

open scoped Classical

/-- The permutations of length n with no subsequence in the relative order of P. -/
def avoid (P : Pattern k) (n : ℕ) : Finset (Pattern n) :=
  univ.filter fun Q => ¬ Contains (graph Q) P

/-- The supremum of the average numbers of ones per row in matrices avoiding P.
The order-zero term is zero. For k ≥ 2 this is the Füredi–Hajnal limit. -/
def FH (P : Pattern k) : ℝ :=
  sSup {x : ℝ | ∃ (n : ℕ) (A : Board n), ¬ Contains A P ∧ x = A.card / (n : ℝ)}

/-- The supremum of the n-th roots of the avoidance counts over positive n.
For k ≥ 2 this is the Stanley–Wilf limit. -/
def SW (P : Pattern k) : ℝ :=
  sSup {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = ((avoid P n).card : ℝ) ^ ((n : ℝ)⁻¹)}

open Real Filter
open scoped Topology

/-- The largest number of ones in an n by n matrix avoiding P. -/
def extremal (P : Pattern k) (n : ℕ) : ℕ :=
  (univ.filter (fun A : Board n => ¬ Contains A P)).sup card

/-- The maximum Füredi–Hajnal limit for patterns of length k. -/
def C (k : ℕ) : ℝ := (univ : Finset (Pattern k)).sup' univ_nonempty FH

/-- The maximum Stanley–Wilf limit for patterns of length k. -/
def S (k : ℕ) : ℝ := (univ : Finset (Pattern k)).sup' univ_nonempty SW

/-- Patterns of length k for which at least one of the logarithms of FH and SW is at most t. -/
def small (k : ℕ) (t : ℝ) :=
  (univ : Finset (Pattern k)).filter fun P => min (log (FH P)) (log (SW P)) ≤ t

/-- Patterns of length k whose statistic F is at most k raised to the power α. -/
def below (F : ∀ k, Pattern k → ℝ) (α : ℝ) (k : ℕ) :=
  univ.filter fun P : Pattern k => F k P ≤ (k:ℝ)^α

/-- The logarithm of the number of patterns below the threshold, divided by
log(k!), tends to 2α as k tends to infinity. -/
def CountExponent (F : ∀ k, Pattern k → ℝ) (α : ℝ) : Prop :=
  Tendsto (fun k : ℕ => log (below F α k).card / log k.factorial) atTop (𝓝 (2*α))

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
  sorry

end Maximal
