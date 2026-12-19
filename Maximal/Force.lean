module

public import Maximal.Iteration

@[expose] public section

noncomputable section
namespace Maximal
open Finset
variable {k b D T : ℕ} {η : ℝ}

lemma initial_density {u : ℕ} (hu : 0 < u) {A : Board u}
    (ha : (1 - η) * (u : ℝ)^2 ≤ A.card) : density A η univ univ ≤ 2*η := by
  have hc : ((univ : Finset (Fin u × Fin u)) \ A).card + A.card = u*u := by
    rw [card_sdiff_add_card_eq_card (subset_univ A)]
    simp
  have hcr : (((univ : Finset (Fin u × Fin u)) \ A).card : ℝ) + A.card = (u:ℝ)*u :=
    by exact_mod_cast hc
  simp only [density, univ_product_univ, card_univ, Fintype.card_fin]
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  nlinarith

theorem force_of_budgets (P : Pattern k) (hk : 0 < k)
    (hb : 2 ≤ b) (he : 0 < η) (he' : η < 1)
    (ht : 2 * (b:ℝ)^2 * Real.log (2/η) ≤ T)
    (hs : k * 4^D ≤ b^D) (hf : (216:ℝ)^D * (2*η*Real.sqrt k) < 1) :
    Forces P (b^(D*T)) η := by
  intro A hA
  have hb' : 0 < b := by omega
  have hu : 0 < b^(D*T) := by positivity
  let f : Fin k → Unit := fun _ => ()
  let I : Unit → Finset (Fin (b^(D*T))) := fun _ => univ
  have hI (r : Unit) : (I r).Nonempty ∧ b^(D*T) ∣ (I r).card := by
    have := Fin.pos_iff_nonempty.mp hu
    exact ⟨univ_nonempty, by simp [I]⟩
  have hO (e : Pattern k) : OrderedAxis e f I := fun _ _ _ h => (h rfl).elim
  have hS : SizeBudget b D f := by
    intro r
    right
    cases r
    simpa [fibre,f] using hs
  have hW : wt f f () () * density A η univ univ ≤ 2*η*Real.sqrt k := by
    rw [mul_comm (2*η)]
    simpa [wt,cell,fibre,f] using
      mul_le_mul_of_nonneg_left (initial_density hu hA) (Real.sqrt_nonneg (k:ℝ))
  exact iterate_cuts hb he he' ht f f I I hI hI (hO _) (hO P) hS hS _
    (by positivity) hf (by rintro ⟨⟩; simpa [I] using hW)
    (by rintro ⟨⟩; simpa [I] using hW)
end Maximal
