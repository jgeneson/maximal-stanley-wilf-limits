module

public import Maximal.LowerEvents

@[expose] public section

noncomputable section
open Finset
namespace Maximal.Lower
open scoped Classical

/-! A union bound over both families of marked trees. -/

lemma union_bound {α ι : Type*} [DecidableEq α] (s : Finset α) {p : ℝ}
    (hp : p ∈ Set.Icc (0:ℝ) 1) (U : Finset ι) (A : ι → Finset α)
    (bad : Finset α → Prop) (hb : ∀ X, bad X → ∃ i ∈ U, A i ⊆ X) :
    (∑ X ∈ s.powerset, if bad X then wt s p X else 0) ≤ ∑ i ∈ U, p^#(A i) := by
  calc
    _ ≤ ∑ X ∈ s.powerset, ∑ i ∈ U, if A i ⊆ X then wt s p X else 0 := by
      refine sum_le_sum ?_
      intro X _
      have hn (i : ι) (_ : i ∈ U) : 0 ≤ if A i ⊆ X then wt s p X else 0 := by
        split_ifs
        · exact wt_nn _ hp _
        · exact le_rfl
      by_cases h : bad X
      · obtain ⟨i,hi,e⟩ := hb X h
        rw [ite_eq_left h]
        simpa only [ite_eq_left e] using single_le_sum hn hi
      · rw [ite_eq_right h]
        exact sum_nonneg hn
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      by_cases h : A i ⊆ s
      · exact (wt_pres h p).le
      · rw [sum_eq_zero fun X hX => ite_eq_right fun e => h (e.trans (mem_powerset.mp hX))]
        exact pow_nonneg hp.1 _

variable {h k : ℕ} {S : Grid} {m n : Lab} {p : ℝ}

/-- A fixed pair with w nodes forces at least 1024hw different rectangles.
Grouping the required rectangles in sets of 4·64h bounds the probability
that they all survive by (1/2)^(4w). -/
lemma req_probability (hd : Core S (2048*h))
    (hp : p ∈ Set.Icc (0:ℝ) 1) (ep : p^(64*h) = 3/4)
    (hm : Admissible (6*h) (rows S) m) (hn : Admissible (6*h) (cols S) n) :
    p^#(req (6*h) S m n) ≤ (1/2:ℝ)^(4 * nodes (6*h) (rows S) (cols S) (m,n)) := by
  let w := nodes (6*h) (rows S) (cols S) (m,n)
  have large : 2048*h*w ≤ 2 * #(req (6*h) S m n) := req_size hd hm hn
  have le : 64*h*4*(4*w) ≤ #(req (6*h) S m n) := by nlinarith
  have hp4 : p^(64*h*4) ≤ 1/2 := by rw [pow_mul,ep]; norm_num
  refine (pow_le_pow_of_le_one hp.1 hp.2 le).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg hp.1 _) hp4 _

/-- Group the union bound by the total number w of nodes in the two trees.
For fixed w the product 2^(3w)·(1/2)^(4w) is (1/2)^w. -/
lemma sum_pairs (hh : 1 ≤ h) (hd : Core S (2048*h))
    (hp : p ∈ Set.Icc (0:ℝ) 1) (ep : p^(64*h) = 3/4)
    {U V : Finset Lab} (hu : ∀ m ∈ U, Admissible (6*h) (rows S) m)
    (hv : ∀ n ∈ V, Admissible (6*h) (cols S) n) :
    (∑ z ∈ U ×ˢ V, p^#(req (6*h) S z.1 z.2)) ≤ (1/2:ℝ)^(2*h) := by
  let W := nodes (6*h) (rows S) (cols S)
  let L := (U ×ˢ V).sup W + 1
  have lower (z) (hz : z ∈ U ×ˢ V) : W z ∈ Ico (2*h+1) L := by
    have low := hd.degree.trans (hv _ (mem_product.mp hz).2).size
    refine mem_Ico.mpr ⟨?_,Nat.lt_succ_of_le (le_sup (f:=W) hz)⟩
    unfold W nodes
    omega
  obtain ⟨e,he⟩ := hd.1
  have hr : (rows S).Nonempty := ⟨e.1, mem_image_of_mem _ he⟩
  have hc : (cols S).Nonempty := ⟨e.2, mem_image_of_mem _ he⟩
  rw [← sum_fiberwise_of_maps_to lower]
  calc
    _ ≤ ∑ w ∈ Ico (2*h+1) L, (1/2:ℝ)^w := by
      apply sum_le_sum
      intro w _
      calc
        _ ≤ ∑ _z ∈ (U ×ˢ V).filter (fun z => W z = w), (1/2:ℝ)^(4*w) := by
          apply sum_le_sum
          intro z hz
          obtain ⟨hz,hw⟩ := mem_filter.mp hz
          rw [← hw]
          exact req_probability hd hp ep (hu _ (mem_product.mp hz).1)
            (hv _ (mem_product.mp hz).2)
        _ ≤ (2:ℝ)^(3*w) * (1/2:ℝ)^(4*w) := by
          rw [sum_const,nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast pair_count hr hc hu hv w
        _ = (1/2:ℝ)^w := by
          rw [show 4*w = 3*w + w by omega,pow_add,← mul_assoc,← mul_pow]
          norm_num
    _ ≤ (1/2:ℝ)^(2*h+1) / (1-1/2) :=
      geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = (1/2:ℝ)^(2*h) := by rw [pow_succ]; ring

lemma bad_mass {P : Pattern k} {f g : Fin k → ℕ} (hf : Monotone f) (hg : Monotone g)
    (hS : S ⊆ cells P f g) (s : Finset Rectangle) (hh : 1 ≤ h) (hd : Core S (2048*h))
    (hp : p ∈ Set.Icc (0:ℝ) 1) (ep : p^(64*h) = 3/4) :
    (∑ X ∈ s.powerset, if Contains (matrix (6*h) X) P then wt s p X else 0) ≤
      (1/2:ℝ)^(2*h) := by
  let R := labels (6*h) (rows S) f
  let C := labels (6*h) (cols S) g
  have hr : ∀ m ∈ R, Admissible (6*h) (rows S) m := labels_ok hf (sub_rows hS)
  have hc : ∀ n ∈ C, Admissible (6*h) (cols S) n := labels_ok hg (sub_cols hS)
  refine (union_bound s hp (R ×ˢ C) (fun z => req (6*h) S z.1 z.2)
    (fun X => Contains (matrix (6*h) X) P) ?_).trans (sum_pairs hh hd hp ep hr hc)
  intro X he
  obtain ⟨m,hm,n,hn,e⟩ := forced hS he
  exact ⟨(m,n),mem_product.mpr ⟨hm,hn⟩,e⟩

end Maximal.Lower
