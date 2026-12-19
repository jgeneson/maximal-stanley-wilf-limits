module

public import Maximal.Lower
public import Maximal.TransferLower

@[expose] public section

noncomputable section
open Finset
namespace Maximal.Lower
open scoped Classical

/-! Quantitative bounds for arbitrary pattern sizes and contractions. -/

variable {k h : ℕ} {P : Pattern k}

lemma image_down {r : ℕ} (P : Pattern k) (q : Fin k → Fin r) :
    #(Transfer.down (graph P) q) = #(cells P (Fin.val ∘ q) (Fin.val ∘ q)) := by
  let F := fun x : Fin r × Fin r => (x.1.val,x.2.val)
  have hi : Function.Injective F := fun _ _ h =>
    Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  rw [← card_image_of_injective _ hi]
  simp [Transfer.down,graph,image_image,cells,F,Function.comp_def]

lemma image_bound {r : ℕ} (q : Fin k → Fin r) : #(univ.image (Fin.val ∘ q)) ≤ r := by
  have hs : univ.image (Fin.val ∘ q) ⊆ range r := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (q i).isLt
  exact (card_le_card hs).trans_eq (card_range _)

open Real

lemma subpattern {n u : ℕ} {Q : Pattern n} {A : Board u} (h : Contains A P) (hq : Contains (graph P) Q) :
    Contains A Q := by
  obtain ⟨r,c,hr,hc,ha⟩ := h
  obtain ⟨s,t,hs,ht,hb⟩ := hq
  refine ⟨r ∘ s,c ∘ t,hr.comp hs,hc.comp ht,?_⟩
  intro i
  obtain ⟨j,_,hj⟩ := mem_image.mp (hb i)
  obtain ⟨e,e'⟩ := Prod.mk.inj hj
  simpa only [Function.comp_apply,← e,← e'] using ha j

lemma contains_self (P : Pattern k) : Contains (graph P) P :=
  ⟨id,id,strictMono_id,strictMono_id,fun i => mem_image.mpr ⟨i,mem_univ i,rfl⟩⟩

/-- A grid of Q with many occupied cells gives lower bounds for both limits
of every P containing Q. Take Q = P for the counting bound in Section 6.
For Section 7 use the permutation on the even positions. -/
lemma log_lower_of_cells {n : ℕ} {Q : Pattern n} {f g : Fin n → ℕ}
    (hk : 2 ≤ k) (hh : 2 ≤ h) (hp : Contains (graph P) Q)
    (hf : Monotone f) (hg : Monotone g)
    (hz : 2048*h*(#(univ.image f)+#(univ.image g)) < #(cells Q f g)) :
    (h:ℝ) * log 2 ≤ min (log (FH P)) (log (SW P)) := by
  obtain ⟨A,ha,hc⟩ := dyadic hf hg (by omega) hz
  have ha' : ¬ Contains A P := fun e => ha (subpattern e hp)
  have h₁ := Real.log_le_log (by positivity) (FH_lower hk ha' hc)
  have h₂ := Real.log_le_log (by positivity) (SW_lower hk hh ha' hc)
  rw [Real.log_pow] at h₁ h₂
  exact le_min h₁ h₂

lemma sparse_log (hk : 2 ≤ k) (hh : 2 ≤ h)
    (hl : min (log (FH P)) (log (SW P)) < (h:ℝ) * log 2) :
    Transfer.Sparse (4096*h) (graph P) := by
  intro r q hq
  rw [image_down]
  by_contra! hn
  let f := Fin.val ∘ q
  have hF : Monotone f := fun _ _ h' => hq h'
  have e : #(univ.image f) ≤ r := image_bound q
  have hz : 2048*h*(#(univ.image f)+#(univ.image f)) < #(cells P f f) := by
    refine lt_of_le_of_lt ?_ hn
    nlinarith
  exact hl.not_ge (log_lower_of_cells hk hh (contains_self P) hF hF hz)

end Maximal.Lower

namespace Maximal
open Real
open scoped Classical
variable {k : ℕ}

/-- Count of small patterns in any subfamily, with an explicit absolute constant. -/
theorem small_count (hk : 2 ≤ k) {t : ℝ} (ht : 1 ≤ t) (S : Finset (Pattern k))
    (hs : ∀ P ∈ S, min (log (FH P)) (log (SW P)) ≤ t) :
    (S.card:ℝ) ≤ (2^64*t^2)^k := by
  let h := ⌈2*t⌉₊
  have h₁ : 2*t ≤ (h:ℝ) := Nat.le_ceil _
  have h₂ : (h:ℝ) < 2*t + 1 := Nat.ceil_lt_add_one (by linarith)
  have hh : 2 ≤ h := by exact_mod_cast (show (2:ℝ) ≤ h by linarith)
  have he : t < (h:ℝ) * log 2 := by nlinarith [log_two_gt_d9]
  have hD : 1 ≤ 4096*h := by omega
  have hb := Transfer.perm_count (4096*h) hD S
    (fun P hP => Lower.sparse_log hk hh ((hs P hP).trans_lt he))
  calc
    _ ≤ ((2:ℝ)^32 * (3 * (2*(4096*h)^2)))^k := by exact_mod_cast hb
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      have hh' : (4096*(h:ℝ))^2 ≤ (12288*t)^2 := by
        apply pow_le_pow_left₀ (by positivity)
        linarith
      nlinarith [sq_nonneg t]

def small (k : ℕ) (t : ℝ) :=
  (univ : Finset (Pattern k)).filter fun P => min (log (FH P)) (log (SW P)) ≤ t

theorem small_bound (hk : 2 ≤ k) {t : ℝ} (ht : 1 ≤ t) :
    ((small k t).card:ℝ) ≤ (2^64*t^2)^k :=
  small_count hk ht _ fun _ h => (mem_filter.mp h).2

end Maximal
