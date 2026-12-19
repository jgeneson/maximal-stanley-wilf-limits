module

public import Maximal.Mass

@[expose] public section

/-! The weighted row estimate. Apply to the transpose for columns. -/
noncomputable section
namespace Maximal
open Finset
variable {k b : ℕ} {R C : Type} [DecidableEq R] [DecidableEq C] [Fintype C]

lemma refined_row (f : Fin k → R) (g : Fin k → C) (a d : Fin k → Fin b)
    (h : R → C → ℝ) (hn : ∀ r c, 0 ≤ h r c) {M : ℝ} (hm : 0 < M) (hb : 0 < b)
    (r : R) (i : Fin b) (hr : ∑ c, wt f g r c * h r c ≤ M)
    (hsize : (fibre (splitAt f a) (r,i)).card ≤ 1 ∨
       ∑ x ∈ fibre (splitAt f a) (r,i), mass f g h x ≤ 4*M/b) :
    ∑ q : C × Fin b, wt (splitAt f a) (splitAt g d) (r,i) q * h r q.1 ≤ 2*M := by
  let s := fibre (splitAt f a) (r,i)
  let W := fun q : C × Fin b => wt (splitAt f a) (splitAt g d) (r,i) q * h r q.1
  let H := fun c => wt f g r c * h r c
  let v := fun q : C × Fin b => ∑ x ∈ cell (splitAt f a) (splitAt g d) (r,i) q, mass f g h x
  have hv (q) : 0 ≤ v q :=
    sum_nonneg fun x _ => div_nonneg (hn _ _) (wt_nonneg _ _ _ _)
  have hH (c) : 0 ≤ H c := mul_nonneg (wt_nonneg _ _ _ _) (hn _ _)
  change ∑ q, W q ≤ 2*M
  rcases hsize with hs | hs
  · have hq (q : C × Fin b) : W q ≤ ∑ _x ∈ s with splitAt g d _x = q, M := by
      obtain ⟨c,j⟩ := q
      let t := cell (splitAt f a) (splitAt g d) (r,i) (c,j)
      change wt (splitAt f a) (splitAt g d) (r,i) (c,j) * h r c ≤ ∑ _x ∈ t, M
      by_cases he : t = ∅
      · change Real.sqrt (t.card:ℝ) * h r c ≤ _
        simp [he]
      have h1 : wt (splitAt f a) (splitAt g d) (r,i) (c,j) ≤ wt f g r c :=
        Real.sqrt_le_sqrt (by exact_mod_cast card_le_card (cell_sub f g a d r i c j))
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr he
      exact (mul_le_mul_of_nonneg_right h1 (hn r c)).trans
        (((single_le_sum (fun c _ => hH c) (mem_univ c)).trans hr).trans
          (single_le_sum (f := fun _ => M) (fun _ _ => hm.le) hx))
    refine (sum_le_sum (fun q _ => hq q)).trans ?_
    rw [sum_fiberwise s (splitAt g d) (fun _ => M), sum_const, nsmul_eq_mul]
    have hc : (s.card:ℝ) ≤ 1 := by exact_mod_cast hs
    nlinarith
  have he (q : C × Fin b) : W q ≤ Real.sqrt (H q.1) * Real.sqrt (v q) := by
    rw [← Real.sqrt_mul (hH _)]
    apply Real.le_sqrt_of_sq_le
    exact (child_identity f g a d h r i q.1 q.2).le
  refine (sum_le_sum (fun q _ => he q)).trans
    ((Real.sum_sqrt_mul_sqrt_le univ (f := fun q : C × Fin b => H q.1) (fun _ => hH _) hv).trans ?_)
  have hsum : ∑ q : C × Fin b, H q.1 ≤ (b:ℝ)*M := by
    rw [Fintype.sum_prod_type]
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, H]
      using (show ∑ c, ∑ _ : Fin b, H c ≤ (b:ℝ)*M by
        simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
        exact mul_le_mul_of_nonneg_left hr (by positivity))
  have hsum' : ∑ q, v q ≤ 4*M/b :=
    (sum_fiberwise s (splitAt g d) (mass f g h)).trans_le hs
  rw [← Real.sqrt_mul (sum_nonneg fun q _ => hH q.1)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, (mul_le_mul hsum hsum' (sum_nonneg fun q _ => hv q) (by positivity)).trans ?_⟩
  have hb' : (b:ℝ) ≠ 0 := by positivity
  exact le_of_eq (by field_simp; ring)

end Maximal
