module

public import Maximal.Cuts

@[expose] public section

/-! The two budgets are the cardinality of a fibre and its mass. -/
noncomputable section
namespace Maximal
open Finset
variable {k b : ℕ} {M : ℝ} {R : Type} [DecidableEq R]

def fibre (f : Fin k → R) (r : R) := univ.filter fun x => f x = r

@[simp] lemma inFibre {f : Fin k → R} {r : R} {i : Fin k} :
    i ∈ fibre f r ↔ f i = r := by simp [fibre]

lemma cut_one (s : Finset (Fin k)) (μ : Fin k → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hs : ∑ i ∈ s, μ i ≤ M) (hm : 0 < M) (hb : 0 < b) :
    ∃ f : Fin k → Fin b, (∀ x ∈ s, ∀ y ∈ s, x < y → f x ≤ f y) ∧
      ∀ j, let t := s.filter fun i => f i = j
           t.card ≤ 1 ∨ ((t.card : ℝ)*b ≤ 4*s.card ∧ ∑ i ∈ t, μ i ≤ 4*M/b) := by
  by_cases he : s = ∅
  · exact ⟨fun _ => ⟨0,hb⟩, by simp [he], by simp [he]⟩
  have hp : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  let v := fun i => 1 / (s.card:ℝ) + μ i / M
  have hv : ∀ x ∈ s, 0 < v x :=
    fun x _ => add_pos_of_pos_of_nonneg (by positivity) (div_nonneg (hμ x) hm.le)
  have eq (t : Finset (Fin k)) :
      ∑ i ∈ t, v i = (t.card : ℝ)/s.card + (∑ i ∈ t, μ i)/M := by
    simp [v, sum_add_distrib, div_eq_mul_inv, ← sum_mul]
  have ht : ∑ i ∈ s, v i ≤ 2 := by
    rw [eq, div_self hp.ne']
    linarith [(div_le_one hm).mpr hs]
  obtain ⟨f,hf,h⟩ := midpoint_cut s v hb hv ht
  refine ⟨f,hf,?_⟩
  intro j t
  rcases h j with h | h
  · exact .inl h
  right
  change ∑ i ∈ t, v i ≤ _ at h
  rw [eq] at h
  have hn : 0 ≤ (∑ i ∈ t, μ i) / M := div_nonneg (sum_nonneg fun i _ => hμ i) hm.le
  have hc : 0 ≤ (t.card : ℝ) / s.card := by positivity
  constructor
  · exact (div_le_div_iff₀ hp hb').mp (by linarith : (t.card:ℝ)/s.card ≤ 4/b)
  · rw [le_div_iff₀ hb']
    exact (div_le_div_iff₀ hm hb').mp (by linarith : (∑ i ∈ t, μ i)/M ≤ 4/b)

def splitAt (f : Fin k → R) (g : Fin k → Fin b) (x : Fin k) := (f x, g x)

lemma cut_axis (e : Pattern k) (f : Fin k → R) (μ : Fin k → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hs : ∀ r, ∑ x ∈ fibre f r, μ x ≤ M)
    (hm : 0 < M) (hb : 0 < b) :
    ∃ g : Fin k → Fin b, (∀ x y, f x = f y → e x < e y → g x ≤ g y) ∧
      ∀ r j, let t := fibre (splitAt f g) (r,j)
           t.card ≤ 1 ∨ ((t.card : ℝ)*b ≤ 4*(fibre f r).card ∧ ∑ i ∈ t, μ i ≤ 4*M/b) := by
  let S := fun r => (fibre f r).image e
  have sum_eq (s : Finset (Fin k)) :
      ∑ i ∈ s.image e, μ (e.symm i) = ∑ i ∈ s, μ i := by
    rw [sum_image e.injective.injOn]
    simp
  have hu (r) : ∑ i ∈ S r, μ (e.symm i) ≤ M := (sum_eq _).trans_le (hs r)
  choose G hg hg' using fun r => cut_one (S r) (fun i => μ (e.symm i))
    (fun i => hμ _) (hu r) hm hb
  let g := fun x => G (f x) (e x)
  refine ⟨g, ?_, ?_⟩
  · intro x y hxy he
    unfold g
    rw [hxy]
    exact hg _ _ (mem_image_of_mem _ (inFibre.mpr hxy)) _
      (mem_image_of_mem _ (inFibre.mpr rfl)) he
  intro r j t
  have ht : (S r).filter (fun i => G r i = j) = t.image e := by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    simp [S,t,splitAt,g,e.injective.eq_iff]
    grind
  have h := hg' r j
  dsimp only at h
  rw [ht, card_image_of_injective _ e.injective, sum_eq] at h
  simpa only [S, card_image_of_injective _ e.injective] using h

end Maximal
