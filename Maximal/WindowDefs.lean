module

public import Maximal.Basic

@[expose] public section

noncomputable section
open Finset
namespace Maximal

variable {u b : ℕ}

def density (A : Board u) (η : ℝ) (I J : Finset (Fin u)) : ℝ :=
  η + (((I ×ˢ J) \ A).card : ℝ) / ((I.card : ℝ) * J.card)

def Children (d : ℕ) (I : Finset (Fin u)) (X : Fin b → Finset (Fin u)) : Prop :=
  (∀ i, (X i).Nonempty ∧ X i ⊆ I ∧ b ^ d ∣ (X i).card) ∧
  ∀ i j, i < j → ∀ x ∈ X i, ∀ y ∈ X j, x < y

end Maximal
