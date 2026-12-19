module

public import Maximal.GridBoundChoice
public import Maximal.GridBoundLayout

@[expose] public section

noncomputable section
open Finset
namespace Maximal.Bands
open Grid
variable {m : ℕ}

theorem embed (hm : 0 < m) (z : Families m) (A : Board ((2*m)*(2*m)))
    (hZ : ((univ \ A).card : ℝ) ≤ (m:ℝ)^3/8) : Contains A (build z) := by
  let Z := univ \ A
  obtain ⟨F,hF,hrow⟩ := strips Z (fun t => hi t.1) hm hZ
  obtain ⟨G,hG,hcol⟩ := strips Z (fun t => hi t.2) hm hZ
  let v := cell F G z
  let cost (i j x y : Fin m) := if v i j x y ∈ Z then (1:ℝ) else 0
  have hpos (i j x y : Fin m) : 0 ≤ cost i j x y := by unfold cost; split <;> norm_num
  have hr (i : Fin m) : (∑ j, ∑ x, ∑ y, cost i j x y) ≤ (m:ℝ)^2/8 := by
    refine cost_bound Z (fun t => hi t.1) (F i) (hrow i)
      (fun t => v i t.1 t.2.1 t.2.2) ?_ (by intro t; simp [v,cell])
    rintro ⟨j,x,y⟩ ⟨j',x',y'⟩ he
    obtain ⟨_,hj,hx,hy⟩ := cell_inj hF hG z he
    exact Prod.ext hj (Prod.ext hx hy)
  have hc (j : Fin m) : (∑ i, ∑ x, ∑ y, cost i j x y) ≤ (m:ℝ)^2/8 := by
    refine cost_bound Z (fun t => hi t.2) (G j) (hcol j)
      (fun t => v t.1 j t.2.1 t.2.2) ?_ (by intro t; simp [v,cell])
    rintro ⟨i,x,y⟩ ⟨i',x',y'⟩ he
    obtain ⟨hi,_,hx,hy⟩ := cell_inj hF hG z he
    exact Prod.ext hi (Prod.ext hx hy)
  obtain ⟨f,g,hfg⟩ := translation hm cost hpos hr hc
  have one (i j : Fin m) : v i j (f i) (g j) ∈ A := by
    by_contra hh
    have := hfg i j
    simp [cost, Z, hh] at this
  refine ⟨place F f, place G g, place_order hF _, place_order hG _, fun p => ?_⟩
  simpa only [place,build_apply,lo_pair,hi_pair,v,cell,Equiv.symm_apply_apply]
    using one (hi p) (z.1 (hi p) (lo p))

theorem forcing (hm : 0 < m) {P : Pattern (m*m)} (h : Full P) :
    Forces P ((2*m)*(2*m)) (1/(128*m)) := by
  obtain ⟨z,rfl⟩ := build_surj h
  intro A hA
  apply embed hm
  have e : ((univ \ A).card : ℝ) + A.card = (((2*m)*(2*m):ℕ):ℝ)^2 := by
    exact_mod_cast (show (univ \ A).card + A.card = ((2*m)*(2*m))^2 by
      rw [card_sdiff_add_card_eq_card (subset_univ A)]
      simp [sq])
  have hid : 1/(128*(m:ℝ))*(((2*m)*(2*m):ℕ):ℝ)^2 = (m:ℝ)^3/8 := by
    push_cast
    field_simp; ring
  linarith only [e,hid,hA]

end Maximal.Bands
