module

public import Maximal.LowerCount

@[expose] public section

noncomputable section
open Finset
namespace Maximal.Lower
open scoped Classical

/-! The occupancy parameter d(P) is a maximum over ordered partitions. -/

open Real
variable {k n : ℕ} {P : Pattern k} {Q : Pattern n}

def ratio (P : Pattern k) (f g : Fin k → ℕ) : ℝ :=
  (#(cells P f g) : ℝ) / ((#(univ.image f):ℝ) + #(univ.image g))

def ratios (P : Pattern k) : Set ℝ :=
  {u | ∃ (f g : Fin k → ℕ), Monotone f ∧ Monotone g ∧ u = ratio P f g}

def density (P : Pattern k) : ℝ := sSup (ratios P)

lemma ratios_finite (P : Pattern k) : (ratios P).Finite := by
  let U := range (k+1) ×ˢ range (2*k+1)
  refine (U.finite_toSet.image (fun e => (e.1:ℝ)/e.2)).subset ?_
  rintro _ ⟨f,g,_,_,rfl⟩
  have hs (u : Fin k → ℕ) : #(univ.image u) ≤ k := by
    simpa using (card_image_le (s:=univ) (f:=u))
  have hz : #(cells P f g) ≤ k := card_image_le.trans (by simp)
  refine ⟨(#(cells P f g),#(univ.image f)+#(univ.image g)),?_,?_⟩
  · have := hs f
    have := hs g
    simp only [U,mem_coe,mem_product,mem_range]
    omega
  · simp [ratio]

lemma ratios_nonempty (P : Pattern k) : (ratios P).Nonempty :=
  ⟨_,id ∘ Fin.val,id ∘ Fin.val,fun _ _ h => h,fun _ _ h => h,rfl⟩

lemma density_attained (P : Pattern k) :
    ∃ f g : Fin k → ℕ, Monotone f ∧ Monotone g ∧ density P = ratio P f g :=
  (ratios_nonempty P).csSup_mem (ratios_finite P)

lemma ratio_le_density {f g : Fin k → ℕ} (hf : Monotone f) (hg : Monotone g) :
    ratio P f g ≤ density P :=
  le_csSup (ratios_finite P).bddAbove ⟨f,g,hf,hg,rfl⟩

lemma density_le_sqrt (P : Pattern k) : 2*density P ≤ √(k:ℝ) := by
  obtain ⟨f,g,_,_,hd⟩ := density_attained P
  rw [hd,ratio]
  have hsub : cells P f g ⊆ univ.image f ×ˢ univ.image g := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_image_of_mem _ (mem_univ _),mem_image_of_mem _ (mem_univ _)⟩
  have hm := card_le_card hsub
  rw [card_product] at hm
  have hl : #(cells P f g) ≤ k := card_image_le.trans (by simp)
  let z := (#(cells P f g) : ℝ)
  let r := (#(univ.image f) : ℝ)
  let s := (#(univ.image g) : ℝ)
  have hz : 0 ≤ z := by unfold z; positivity
  have he : z^2 ≤ (k:ℝ)*(r*s) := by
    rw [sq]
    unfold z r s
    exact_mod_cast Nat.mul_le_mul hl hm
  by_cases hn : 0 < r+s
  · rw [← mul_div_assoc, div_le_iff₀ hn]
    have he' : (2*z)^2 ≤ (√(k:ℝ)*(r+s))^2 := by
      rw [mul_pow (√(k:ℝ)), Real.sq_sqrt (by positivity)]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sq_nonneg (r-s))]
    exact le_of_sq_le_sq he' (by positivity)
  · have : r+s=0 := le_antisymm (le_of_not_gt hn) (by unfold r s;positivity)
    change 2*(z/(r+s)) ≤ _
    simp [this]

lemma cells_le {t : ℝ} (hk : 2 ≤ k) (ht : 1 ≤ t) (hp : Contains (graph P) Q)
    (hlog : min (log (FH P)) (log (SW P)) ≤ t)
    {f g : Fin n → ℕ} (hf : Monotone f) (hg : Monotone g) :
    (#(cells Q f g):ℝ) ≤ 6144*t*((#(univ.image f):ℝ)+#(univ.image g)) := by
  let h := ⌈2*t⌉₊
  have h₁ : 2*t ≤ (h:ℝ) := Nat.le_ceil _
  have h₂ : (h:ℝ) < 2*t + 1 := Nat.ceil_lt_add_one (by linarith)
  have hh : 2 ≤ h := by exact_mod_cast (show (2:ℝ) ≤ h by linarith)
  have he : t < (h:ℝ)*log 2 := by nlinarith [log_two_gt_d9]
  have hu : #(cells Q f g) ≤ 2048*h*(#(univ.image f)+#(univ.image g)) := by
    by_contra! hz
    exact (hlog.trans_lt he).not_ge (log_lower_of_cells hk hh hp hf hg hz)
  calc
    _ ≤ 2048*(h:ℝ)*((#(univ.image f):ℝ)+#(univ.image g)) := by exact_mod_cast hu
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma density_le_log (P : Pattern k) (hk : 2 ≤ k) :
    density P ≤ 6144*max 1 (min (log (FH P)) (log (SW P))) := by
  obtain ⟨f,g,hf,hg,hd⟩ := density_attained P
  have i : Fin k := ⟨0,by omega⟩
  have rpos : 0 < #(univ.image f) :=
    card_pos.mpr ⟨_,mem_image_of_mem _ (mem_univ i)⟩
  rw [hd,ratio,div_le_iff₀ (by positivity)]
  exact cells_le hk (le_max_left _ _) (contains_self P) (le_max_right _ _) hf hg

end Maximal.Lower
