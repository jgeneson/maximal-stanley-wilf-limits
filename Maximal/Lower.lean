module

public import Maximal.LowerBad
public import Maximal.TransferLimitsJoin

@[expose] public section

noncomputable section
open Finset
namespace Maximal.Lower
open scoped Classical

/-! A dense board avoiding any permutation with many occupied cells.
The same board gives a lower bound on the Stanley–Wilf limit
by counting partial matchings in TransferLower. -/
variable {h k : ℕ} {p : ℝ}

def tests (h : ℕ) (z : Fin (2^h) × Fin (2^h)) : Finset Rectangle :=
  path h z.1.val ×ˢ path h z.2.val

def space (h : ℕ) : Finset Rectangle := univ.biUnion (tests h)

lemma path_exact (h a : ℕ) : #(path h a) = h+1 := by
  unfold path spine
  rw [card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)]
  simp

lemma path_size (h a : ℕ) : #(path h a) ≤ h+1 := (path_exact h a).le

lemma tests_exact (h : ℕ) (z : Fin (2^h) × Fin (2^h)) :
    #(tests h z) = (h+1)^2 := by
  rw [tests,card_product,path_exact,path_exact,sq]

lemma tests_size (hh : 1 ≤ h) (z : Fin (2^(6*h)) × Fin (2^(6*h))) :
    #(tests (6*h) z) ≤ 64*h*h := by
  rw [tests_exact]
  nlinarith

/-- Each position depends on one rectangle for each pair of levels. -/
lemma expected_ones (D : ℕ) (p : ℝ) :
    (∑ X ∈ (space D).powerset, wt (space D) p X * #(matrix D X)) =
      (2:ℝ)^(2*D) * p^((D+1)^2) := by
  have e (X : Finset Rectangle) : (#(matrix D X):ℝ) =
      ∑ z, if tests D z ⊆ X then (1:ℝ) else 0 := by
    rw [sum_boole]
    rfl
  simp_rw [e,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  calc
    _ = ∑ _z : Fin (2^D) × Fin (2^D), p^((D+1)^2) := by
      apply sum_congr rfl
      intro z _
      have hs : tests D z ⊆ space D := fun y hy => mem_biUnion.mpr ⟨z,mem_univ _,hy⟩
      rw [wt_pres hs p,tests_exact]
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_pow,Nat.cast_ofNat, ← pow_add,two_mul]

lemma good_mass (hh : 1 ≤ h) (hp : p ∈ Set.Icc (0:ℝ) 1) (ep : p^(64*h) = 3/4) :
    (2:ℝ)^(12*h)*(3/4)^h ≤
    ∑ X ∈ (space (6*h)).powerset, wt (space (6*h)) p X * #(matrix (6*h) X) := by
  rw [expected_ones,show 2*(6*h)=12*h by omega, ← ep, ← pow_mul]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hp.1 hp.2 (show (6*h+1)^2 ≤ 64*h*h by nlinarith)) (by positivity)

/-- Keep just the terms of indices zero and h in (1/2 + 1/4)^h. -/
lemma room (hh : 1 ≤ h) :
    (2:ℝ)^(11*h) + 2^(12*h)*(1/2)^(2*h) ≤ (2:ℝ)^(12*h)*(3/4)^h := by
  let a (i : ℕ) := (1/2:ℝ)^i * (1/4:ℝ)^(h-i) * ↑(h.choose i)
  have hs : ({0,h} : Finset ℕ) ⊆ range (h+1) := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    exact mem_range.mpr (by omega)
  have ht : (1/2:ℝ)^h + (1/4:ℝ)^h ≤ (3/4:ℝ)^h := by
    have hsum := sum_le_sum_of_subset_of_nonneg (f := a) hs
      (by intro i _ _; unfold a; positivity)
    rw [show (3/4:ℝ) = 1/2+1/4 by norm_num,add_pow]
    simpa [a,show 0 ≠ h by omega,add_comm] using hsum
  have e : (2:ℝ)^(11*h) = 2^(12*h) * (1/2)^h := by
    rw [show 12*h=11*h+h by omega,pow_add,mul_assoc,← mul_pow]
    norm_num
  rw [e,← mul_add,pow_mul (1/2:ℝ) 2 h,show (1/2:ℝ)^2 = 1/4 by norm_num]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

lemma select_probability (hh : 1 ≤ h) : ∃ p ∈ Set.Icc (0:ℝ) 1, p^(64*h) = 3/4 := by
  refine ⟨(3/4:ℝ)^(((64*h:ℕ):ℝ)⁻¹), ⟨by positivity, ?_⟩,
    Real.rpow_inv_natCast_pow (by norm_num) (by omega)⟩
  exact Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)

theorem dyadic {P : Pattern k} {f g : Fin k → ℕ} (hf : Monotone f) (hg : Monotone g)
    (hh : 1 ≤ h) (hz : 2048*h*(#(univ.image f)+#(univ.image g)) < #(cells P f g)) :
    ∃ A : Board (2^(6*h)), ¬ Contains A P ∧ 2^(11*h) ≤ A.card := by
  have h₁ : #(rows (cells P f g)) ≤ #(univ.image f) :=
    card_le_card (sub_rows (P := P) (g := g) Subset.rfl)
  have h₂ : #(cols (cells P f g)) ≤ #(univ.image g) :=
    card_le_card (sub_cols (P := P) (f := f) Subset.rfl)
  obtain ⟨S,hs,hd⟩ := core_exists (cells P f g) (2048*h)
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add h₁ h₂)) hz)
  obtain ⟨p,hp,ep⟩ := select_probability hh
  let U := space (6*h)
  have hbad := bad_mass hf hg hs U hh hd hp ep
  have hgood := good_mass hh hp ep
  have hk : 2 ≤ k := by
    have hcard : #(cells P f g) ≤ k := card_image_le.trans (by simp)
    let i : Fin k := ⟨0,by omega⟩
    have hr : 0 < #(univ.image f) := card_pos.mpr ⟨_,mem_image_of_mem f (mem_univ i)⟩
    have := Nat.mul_le_mul (show 1 ≤ 2048*h by omega)
      (show 1 ≤ #(univ.image f) + #(univ.image g) by omega)
    omega
  let Z (X : Finset Rectangle) := if Contains (matrix (6*h) X) P then wt U p X else 0
  let q := ∑ X ∈ U.powerset, Z X
  let E : ℝ := extremal P (2^(6*h))
  have hq : 0 ≤ q := by
    apply sum_nonneg
    intro X _
    unfold Z
    split
    · exact wt_nn U hp X
    · exact le_rfl
  have hsize (A : Board (2^(6*h))) : (A.card : ℝ) ≤ (2:ℝ)^(12*h) := by
    have e : A.card ≤ 2^(12*h) := by
      refine (card_le_univ A).trans ?_
      rw [Fintype.card_prod,Fintype.card_fin,← pow_add,show 6*h+6*h=12*h by omega]
    exact_mod_cast e
  -- In the avoiding case we use ex(N,P). In the other case we use N².
  have upper : (∑ X ∈ U.powerset, wt U p X * #(matrix (6*h) X)) ≤
      E + 2^(12*h)*(1/2)^(2*h) := by
    calc
      _ ≤ ∑ X ∈ U.powerset, ((wt U p X - Z X)*E + Z X*2^(12*h)) := by
        apply sum_le_sum
        intro X _
        have hw := wt_nn U hp X
        unfold Z
        split_ifs with hc
        · rw [sub_self,zero_mul,zero_add]
          exact mul_le_mul_of_nonneg_left (hsize _) hw
        · rw [sub_zero,zero_mul,add_zero]
          apply mul_le_mul_of_nonneg_left _ hw
          unfold E
          exact_mod_cast le_extremal hc
      _ = (1-q)*E + q*2^(12*h) := by
        rw [sum_add_distrib,← sum_mul,← sum_mul,sum_sub_distrib,wt_sum]
      _ ≤ E + 2^(12*h)*(1/2)^(2*h) := by
        apply add_le_add
        · exact mul_le_of_le_one_left (by unfold E; positivity) (by linarith)
        · rw [mul_comm q]
          exact mul_le_mul_of_nonneg_left hbad (by positivity)
  have lower : (2:ℝ)^(11*h) ≤ E :=
    le_of_add_le_add_right (((room hh).trans hgood).trans upper)
  obtain ⟨A,ha,he⟩ := extremal_witness hk P (2^(6*h))
  refine ⟨A,ha,?_⟩
  rw [he]
  unfold E at lower
  exact_mod_cast lower

end Maximal.Lower
