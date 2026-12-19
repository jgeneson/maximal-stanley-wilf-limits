module

public import Mathlib

@[expose] public section

/-! Finite permutation patterns. We use the least uniform growth constants,
equivalently the suprema of the normalized extremal and counting functions. -/
noncomputable section
open Finset
namespace Maximal

abbrev Pattern (k : ℕ) := Equiv.Perm (Fin k)
abbrev Board (n : ℕ) := Finset (Fin n × Fin n)

variable {k n : ℕ}

def Contains (A : Board n) (P : Pattern k) : Prop :=
  ∃ r c : Fin k → Fin n, StrictMono r ∧ StrictMono c ∧ ∀ i, (r i, c (P i)) ∈ A

def graph (P : Pattern k) : Board k :=
  univ.image fun i => (i, P i)

open scoped Classical in
def avoid (P : Pattern k) (n : ℕ) : Finset (Pattern n) :=
  univ.filter fun Q => ¬ Contains (graph Q) P

def FH (P : Pattern k) : ℝ :=
  sSup {x : ℝ | ∃ (n : ℕ) (A : Board n), ¬ Contains A P ∧ x = A.card / (n : ℝ)}

def SW (P : Pattern k) : ℝ :=
  sSup {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = ((avoid P n).card : ℝ) ^ ((n : ℝ)⁻¹)}

def Forces (P : Pattern k) (u : ℕ) (η : ℝ) : Prop :=
  ∀ A : Board u, (1 - η) * (u : ℝ)^2 ≤ A.card → Contains A P

end Maximal
