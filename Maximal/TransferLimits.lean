module

public import Maximal.TransferLimitsJoin

@[expose] public section

/-! The least uniform constants are the two classical limits. -/

noncomputable section
open Filter Real
open scoped Topology

namespace Maximal
variable {k : ℕ}

/-- A superadditive sequence bounded above after normalization converges to
a value at least as large as every positive-index normalized term. -/
private lemma limit_aux (f : ℕ → ℝ) (h : ∀ m n, f m + f n ≤ f (m+n))
    (C : ℝ) (hb : ∀ n, f n / n ≤ C) :
    ∃ x, Tendsto (fun n : ℕ => f n / n) atTop (𝓝 x) ∧ ∀ n : ℕ, 0 < n → f n / n ≤ x := by
  have hs : Subadditive (fun n => -f n) := by
    intro m n
    dsimp
    linarith [h m n]
  have hb' : BddBelow (Set.range fun n : ℕ => -f n / n) := by
    refine ⟨-C,?_⟩
    rintro _ ⟨n,rfl⟩
    simpa [neg_div] using neg_le_neg (hb n)
  refine ⟨-hs.lim,?_,?_⟩
  · simpa [neg_div] using (hs.tendsto_lim hb').neg
  · intro n hn
    simpa [neg_div] using neg_le_neg (hs.lim_le_div hb' hn.ne')

theorem FH_limit (hk : 2 ≤ k) (P : Pattern k) :
    Tendsto (fun n : ℕ => (extremal P n : ℝ) / n) atTop (𝓝 (FH P)) := by
  have hb (n : ℕ) : (extremal P n:ℝ) / n ≤ FH P := by
    obtain ⟨A,ha,hc⟩ := extremal_witness hk P n
    rw [← hc]
    exact FH_ge_card hk ha
  obtain ⟨x,hx,hu⟩ := limit_aux (fun n => (extremal P n : ℝ))
    (fun a b => by exact_mod_cast extremal_add hk P a b) (FH P) hb
  suffices he : x = FH P from he ▸ hx
  apply le_antisymm (le_of_tendsto hx (Eventually.of_forall hb))
  apply csSup_le
  · exact ⟨_,1,∅,avoids_smaller (show 1 < k by omega) _ _,rfl⟩
  · rintro _ ⟨n,A,ha,rfl⟩
    cases n.eq_zero_or_pos with
    | inl hz =>
      subst n
      have hp := hu 1 (by decide)
      simp only [Nat.cast_zero,div_zero]
      exact le_trans (by positivity) hp
    | inr hn =>
      exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast le_extremal ha)
        (Nat.cast_nonneg n)) (hu n hn)

theorem SW_limit (hk : 2 ≤ k) (P : Pattern k) :
    Tendsto (fun n : ℕ => ((avoid P n).card : ℝ) ^ ((n:ℝ)⁻¹)) atTop (𝓝 (SW P)) := by
  let f (n : ℕ) := log (avoid P n).card
  have hp (n : ℕ) : (0:ℝ) < (avoid P n).card := by exact_mod_cast avoid_pos hk P n
  have hs (m n) : f m + f n ≤ f (m+n) := by
    unfold f
    rw [← log_mul (hp m).ne' (hp n).ne']
    exact log_le_log (mul_pos (hp m) (hp n)) (by exact_mod_cast avoid_mul hk P m n)
  have he (n : ℕ) : exp (f n / n) = ((avoid P n).card : ℝ) ^ ((n:ℝ)⁻¹) := by
    rw [rpow_def_of_pos (hp n),div_eq_mul_inv]
  have hb (n : ℕ) : f n / n ≤ log (SW P) := by
    rcases n.eq_zero_or_pos with rfl|hn
    · simpa using log_nonneg (SW_one hk P)
    · apply (le_log_iff_exp_le (lt_of_lt_of_le zero_lt_one (SW_one hk P))).mpr
      rw [he]
      exact SW_ge_count hk hn
  obtain ⟨x,hx,hu⟩ := limit_aux f hs (log (SW P)) hb
  have ht := hx.rexp.congr he
  suffices h : exp x = SW P from h ▸ ht
  refine le_antisymm ?_ ?_
  · exact le_of_tendsto ht ((eventually_gt_atTop 0).mono fun n hn => SW_ge_count hk hn)
  · apply csSup_le
    · exact ⟨_,1,by norm_num,rfl⟩
    · rintro _ ⟨n,hn,rfl⟩
      rw [← he]
      exact exp_le_exp.mpr (hu n hn)

end Maximal
