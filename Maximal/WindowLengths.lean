module

public import Maximal.WindowWalk

@[expose] public section

/-! The exact length of every subdivision and its interval property.
The same depth works for all children of a chosen interval. -/

noncomputable section
open Finset
namespace Maximal.Window

variable {u b T t : ℕ} {I X : Axis u}

def Consecutive (I X : Axis u) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ I, x ≤ z → z ≤ y → z ∈ X

lemma child_consecutive {I : Axis u} (hd : b ∣ I.card) (i : Fin b) :
    Consecutive I (cut b I i) := by
  intro x hx y hy z hz hxz hzy
  have h : ∃ j, z ∈ cut b I j := by
    by_contra! hn
    have hh := cut_sum hd (fun a => if a = z then (1:ℝ) else 0)
    simp [hn, hz] at hh
  obtain ⟨j,hj⟩ := h
  rcases lt_trichotomy i j with lt|eq|gt
  · exact False.elim (hzy.not_gt (cut_lt I lt y hy z hj))
  · rwa [eq]
  exact False.elim (hxz.not_gt (cut_lt I gt z hj x hx))

private lemma support_step (h : 0 < law b I (t+1) X) :
    ∃ Y, 0 < law b I t Y ∧ ∃ i, cut b Y i = X := by
  rw [law] at h
  by_contra! hn
  apply h.not_ge
  refine sum_nonpos fun Y _ => ?_
  rcases (law_nonneg b t I Y).eq_or_lt with he|hp
  · simp [← he]
  simp [mean, hn Y hp]

private lemma law_shape (hb : 0 < b) (hi : I.Nonempty) (hd : b^t ∣ I.card)
    (hp : 0 < law b I t X) :
    Consecutive I X ∧ X.card * b^t = I.card := by
  induction t generalizing X with
  | zero =>
    have : I = X := by by_contra h; simp [law, h] at hp
    subst X
    exact ⟨fun _ _ _ _ _ hz _ _ => hz, by simp⟩
  | succ t ih =>
    obtain ⟨Y,hy,i,rfl⟩ := support_step hp
    obtain ⟨hcon,hcard⟩ := ih ((pow_dvd_pow b (by omega : t ≤ t+1)).trans hd) hy
    have hy' : b ∣ Y.card :=
      law_dvd (T:=t+1) (d:=0) hb hi (by simpa using hd) (by omega) hy
    constructor
    · intro x hx y hy z hz hxz hzy
      exact child_consecutive hy' i x hx y hy z
        (hcon x (cut_subset Y i hx) y (cut_subset Y i hy) z hz hxz hzy) hxz hzy
    rw [cut_card, pow_succ', ← mul_assoc, Nat.div_mul_cancel hy', hcard]

/-- Every supported choice divides the original length by b^j for some
positive j ≤ T. The same j applies to all b children. -/
theorem pick_lengths (hb : 0 < b) (hi : I.Nonempty) (hd : b^T ∣ I.card)
    (hp : 0 < pick b T I X) :
    ∃ j, 1 ≤ j ∧ j ≤ T ∧ ∀ i, Consecutive I (cut b X i) ∧
      (cut b X i).card * b^j = I.card := by
  have h : ∃ t ∈ range T, 0 < law b I t X := by
    by_contra! hn
    exact hp.not_ge (div_nonpos_of_nonpos_of_nonneg (sum_nonpos hn) (by positivity))
  obtain ⟨t,ht,hx⟩ := h
  have hh := mem_range.mp ht
  have hdiv := (pow_dvd_pow b hh.le).trans hd
  obtain ⟨hcon,hcard⟩ := law_shape hb hi hdiv hx
  have hy : b ∣ X.card := law_dvd (T:=T) (d:=0) hb hi (by simpa using hd) hh hx
  refine ⟨t+1, Nat.succ_pos t, hh, fun i => ⟨?_, ?_⟩⟩
  · intro x hx y hy' z hz hxz hzy
    exact child_consecutive hy i x hx y hy' z
      (hcon x (cut_subset X i hx) y (cut_subset X i hy') z hz hxz hzy) hxz hzy
  rw [cut_card, pow_succ', ← mul_assoc, Nat.div_mul_cancel hy, hcard]

/-- A single choice of subinterval in Lemma 6, including its exact scale. -/
def Subdivision (T d : ℕ) (I : Axis u) (Y : Fin b → Axis u) : Prop :=
  Children d I Y ∧ ∃ j, 1 ≤ j ∧ j ≤ T ∧ ∀ i, Consecutive I (Y i) ∧ (Y i).card * b^j = I.card

theorem pick_subdivision {d : ℕ} (hb : 0 < b) (hi : I.Nonempty) (hd : b^(T+d) ∣ I.card)
    (hp : 0 < pick b T I X) : Subdivision T d I (cut b X) :=
  ⟨pick_children hb hi hd hp,
    pick_lengths hb hi ((pow_dvd_pow b (Nat.le_add_right T d)).trans hd) hp⟩

end Maximal.Window
