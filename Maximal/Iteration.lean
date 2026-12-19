module

public import Maximal.Embedding
public import Maximal.Window

@[expose] public section

/-! Iteration with D subdivisions remaining. -/
noncomputable section
open Finset
namespace Maximal
open Window
variable {k u b T D : ℕ} {A : Board u} {P : Pattern k} {η : ℝ}

/-- Lemma 6. The same cut satisfies the size, exact length and weight bounds.
The parameter d records the power of b needed for the remaining cuts. -/
theorem cut_step {d : ℕ} (hb : 2 ≤ b) (he : 0 < η) (he' : η < 1)
    (ht : 2 * (b:ℝ)^2 * Real.log (2/η) ≤ T)
    {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (f : Fin k → R) (g : Fin k → C) (I : R → Finset (Fin u)) (J : C → Finset (Fin u))
    (hi : ∀ r, (I r).Nonempty ∧ b^(T+d) ∣ (I r).card)
    (hj : ∀ c, (J c).Nonempty ∧ b^(T+d) ∣ (J c).card)
    (ho : OrderedAxis (Equiv.refl _) f I) (hp : OrderedAxis P g J)
    (M : ℝ) (hm : 0 < M)
    (hr : ∀ r, ∑ c, wt f g r c * density A η (I r) (J c) ≤ M)
    (hc : ∀ c, ∑ r, wt f g r c * density A η (I r) (J c) ≤ M) :
    ∃ (a a' : Fin k → Fin b) (X : R → Fin b → Axis u) (Y : C → Fin b → Axis u),
      (∀ r, Subdivision T d (I r) (X r)) ∧ (∀ c, Subdivision T d (J c) (Y c)) ∧
      OrderedAxis (Equiv.refl _) (splitAt f a) (fun r => X r.1 r.2) ∧
      OrderedAxis P (splitAt g a') (fun c => Y c.1 c.2) ∧
      (∀ r i, let t := fibre (splitAt f a) (r,i)
        t.card ≤ 1 ∨ (t.card:ℝ) * b ≤ 4 * (fibre f r).card) ∧
      (∀ c j, let t := fibre (splitAt g a') (c,j)
        t.card ≤ 1 ∨ (t.card:ℝ) * b ≤ 4 * (fibre g c).card) ∧
      (∀ r, ∑ c, wt (splitAt f a) (splitAt g a') r c *
        density A η (X r.1 r.2) (Y c.1 c.2) ≤ 216*M) ∧
      (∀ c, ∑ r, wt (splitAt f a) (splitAt g a') r c *
        density A η (X r.1 r.2) (Y c.1 c.2) ≤ 216*M) := by
  obtain ⟨X,Y,h,hX,hY,hn,hd,hR,hC⟩ :=
    host_windows (T:=T) (d:=d) A I J (wt f g) hb he he' ht hm hi hj (wt_nonneg _ _) hr hc
  have hb' : 0 < b := by omega
  have hm' : 0 < 108 * M := by positivity
  have hμ (x) : 0 ≤ mass f g h x :=
    div_nonneg (hn _ _) (wt_nonneg _ _ _ _)
  obtain ⟨a,ha,hsz⟩ := cut_axis (Equiv.refl _) f (mass f g h) hμ
    (fun r => (mass_sum f g h r).trans_le (hR r)) hm' hb'
  let h' := fun c r => h r c
  have hc' (c) : ∑ r, wt g f c r * h' c r ≤ 108 * M := by
    simpa only [h',wt_flip f g] using hC c
  obtain ⟨a',ha',hsz'⟩ := cut_axis P g (mass g f h')
    (fun _ => div_nonneg (hn _ _) (wt_nonneg _ _ _ _))
    (fun c => (mass_sum g f h' c).trans_le (hc' c)) hm' hb'
  refine ⟨a,a',X,Y,hX,hY,ordered_split ho ha (fun r => (hX r).1),
    ordered_split hp ha' (fun c => (hY c).1),
    fun r i => (hsz r i).imp_right And.left,fun c j => (hsz' c j).imp_right And.left,?_,?_⟩
  all_goals rw [show 216*M = 2*(108*M) by ring]
  · rintro ⟨r,i⟩
    refine le_trans ?_ (refined_row f g a a' h hn hm' hb' r i (hR r)
      ((hsz r i).imp_right And.right))
    exact sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hd r q.1 i q.2) (wt_nonneg _ _ _ _)
  · rintro ⟨c,j⟩
    refine le_trans ?_ (refined_row g f a' a h' (fun c r => hn r c) hm' hb' c j (hc' c)
      ((hsz' c j).imp_right And.right))
    apply sum_le_sum
    intro q _
    rw [wt_flip (splitAt f a) (splitAt g a')]
    exact mul_le_mul_of_nonneg_left (hd q.1 c q.2 j) (wt_nonneg _ _ _ _)

theorem iterate_cuts (hb : 2 ≤ b) (he : 0 < η) (he' : η < 1)
    (ht : 2 * (b:ℝ)^2 * Real.log (2/η) ≤ T)
    {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (f : Fin k → R) (g : Fin k → C) (I : R → Finset (Fin u)) (J : C → Finset (Fin u))
    (hi : ∀ r, (I r).Nonempty ∧ b^(D*T) ∣ (I r).card)
    (hj : ∀ c, (J c).Nonempty ∧ b^(D*T) ∣ (J c).card)
    (ho : OrderedAxis (Equiv.refl _) f I) (hp : OrderedAxis P g J)
    (hs : SizeBudget b D f) (hts : SizeBudget b D g)
    (M : ℝ) (hm : 0 < M) (hfinal : 216^D * M < 1)
    (hr : ∀ r, ∑ c, wt f g r c * density A η (I r) (J c) ≤ M)
    (hc : ∀ c, ∑ r, wt f g r c * density A η (I r) (J c) ≤ M) :
    Contains A P := by
  induction D generalizing R C M with
  | zero =>
    simp only [pow_zero, one_mul] at hfinal
    exact finish he hfinal (fun r => (hi r).1) (fun c => (hj c).1) ho hp hs hts hr
  | succ D ih =>
    simp only [Nat.succ_mul, show D*T+T = T+D*T by omega] at hi hj
    obtain ⟨a,a',X,Y,hX,hY,hord,hord',hsz,hsz',hR,hC⟩ :=
      cut_step (d:=D*T) hb he he' ht f g I J hi hj ho hp M hm hr hc
    have hb' : 0 < b := by omega
    refine ih (splitAt f a) (splitAt g a') (fun q => X q.1 q.2) (fun q => Y q.1 q.2)
      (fun q => ⟨((hX q.1).1.1 q.2).1, ((hX q.1).1.1 q.2).2.2⟩)
      (fun q => ⟨((hY q.1).1.1 q.2).1, ((hY q.1).1.1 q.2).2.2⟩)
      hord hord' (size_step hs hb' hsz) (size_step hts hb' hsz')
      (216*M) (by positivity) ?_ hR hC
    rw [pow_succ] at hfinal
    linarith

end Maximal
