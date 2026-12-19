module

public import Maximal.WindowSplit

@[expose] public section

noncomputable section
open Finset
namespace Maximal.Window

variable {u b T d : ℕ} {I J : Axis u}

def law (b : ℕ) (I : Axis u) : ℕ → Axis u → ℝ
  | 0 => fun X => if I = X then 1 else 0
  | t+1 => fun X => ∑ Y, law b I t Y * mean b (fun i => if cut b Y i = X then 1 else 0)

theorem law_nonneg (b t : ℕ) (I X : Axis u) : 0 ≤ law b I t X := by
  induction t generalizing X with
  | zero => simp only [law]; split <;> norm_num
  | succ t ih =>
    rw [law]
    refine sum_nonneg fun Y _ => mul_nonneg (ih Y) (div_nonneg ?_ (by positivity))
    exact sum_nonneg fun i _ => by split <;> norm_num

def E (b : ℕ) (I : Axis u) (t : ℕ) (f : Axis u → ℝ) :=
  ∑ X, law b I t X * f X

@[simp] theorem E_zero (b : ℕ) (I : Axis u) (f : Axis u → ℝ) : E b I 0 f = f I := by
  simp [E, law, ite_mul]

theorem E_next (b t : ℕ) (I : Axis u) (f : Axis u → ℝ) :
    E b I (t+1) f = E b I t (fun X => mean b (fun i => f (cut b X i))) := by
  simp only [E, law, mean, sum_mul, div_mul_eq_mul_div, mul_assoc, ite_mul,
    one_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro Y _
  rw [← mul_sum, ← sum_div, sum_comm]
  simp

theorem law_sum (hb : 0 < b) (t : ℕ) (I : Axis u) : ∑ X, law b I t X = 1 := by
  have hb' : (b : ℝ) ≠ 0 := by positivity
  have aux : E b I t (fun _ => 1) = 1 := by
    induction t with
    | zero => simp
    | succ t ih => rw [E_next]; simpa [mean, hb'] using ih
  simpa [E] using aux

private theorem exists_pos_of_sum_pos {Z : Type} {s : Finset Z} {f : Z → ℝ}
    (h : 0 < ∑ z ∈ s, f z) : ∃ z ∈ s, 0 < f z := by
  by_contra! hn
  exact h.not_ge (sum_nonpos hn)

theorem law_sub (hb : 0 < b) (t : ℕ) {X : Axis u}
    (hi : I.Nonempty) (hd : b^(t+d) ∣ I.card) (hp : 0 < law b I t X) :
    X.Nonempty ∧ X ⊆ I ∧ b^d ∣ X.card := by
  induction t generalizing X d with
  | zero =>
    have : I = X := by by_contra h; simp [law, h] at hp
    subst X
    exact ⟨hi, Subset.rfl, by simpa using hd⟩
  | succ t ih =>
    rw [law] at hp
    obtain ⟨Y, _, hY⟩ := exists_pos_of_sum_pos hp
    have hy : 0 < law b I t Y := by
      by_contra! h
      rw [le_antisymm h (law_nonneg _ _ _ _), zero_mul] at hY
      exact (lt_irrefl 0) hY
    have hcut : ∃ i, cut b Y i = X := by
      by_contra! h
      simp [mean, h] at hY
    obtain ⟨i, rfl⟩ := hcut
    obtain ⟨hne, hsub, hdv⟩ := ih (d := d+1) (by rwa [show t+(d+1)=t+1+d by omega]) hy
    obtain ⟨hn, hs, hd'⟩ := (cut_children hb hne hdv).1 i
    exact ⟨hn, hs.trans hsub, hd'⟩

theorem law_dvd (hb : 0 < b) (hi : I.Nonempty) (hd : b^(T+d) ∣ I.card)
    {t : ℕ} (ht : t < T) {X : Axis u} (hp : 0 < law b I t X) : b ∣ X.card := by
  have hdiv : b^(t+1) ∣ I.card := (pow_dvd_pow b (by omega : t+1 ≤ T+d)).trans hd
  simpa using (law_sub hb t hi hdiv hp).2.2

def pick (b T : ℕ) (I X : Axis u) := (∑ t ∈ range T, law b I t X) / T

theorem pick_nonneg (b T : ℕ) (I X : Axis u) : 0 ≤ pick b T I X :=
  div_nonneg (sum_nonneg fun _ _ => law_nonneg _ _ _ _) (by positivity)

theorem pick_sum (hb : 0 < b) (ht : 0 < T) (I : Axis u) : ∑ X, pick b T I X = 1 := by
  unfold pick
  rw [← sum_div, sum_comm]
  simp [law_sum hb, ht.ne']

theorem pick_children (hb : 0 < b) (hi : I.Nonempty) (hd : b^(T+d) ∣ I.card)
    {X : Axis u} (hp : 0 < pick b T I X) : Children d I (cut b X) := by
  have hs : 0 < ∑ t ∈ range T, law b I t X := by
    by_contra! h
    exact hp.not_ge (div_nonpos_of_nonpos_of_nonneg h (by positivity))
  obtain ⟨t, ht, hx⟩ := exists_pos_of_sum_pos hs
  have ht' := mem_range.mp ht
  have hdiv := (pow_dvd_pow b (by omega : t+(d+1) ≤ T+d)).trans hd
  obtain ⟨hne, hsub, hdv⟩ := law_sub hb t hi hdiv hx
  obtain ⟨hc, hlt⟩ := cut_children hb hne hdv
  exact ⟨fun i => ⟨(hc i).1, (hc i).2.1.trans hsub, (hc i).2.2⟩, hlt⟩

end Maximal.Window
