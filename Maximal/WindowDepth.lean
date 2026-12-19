module

public import Maximal.WindowLevel

@[expose] public section

noncomputable section
open Finset
namespace Maximal.Window

variable {u b T d : ℕ} {I J : Axis u}

theorem mean_expand (hb : 0 < b) (g : Fin b → Fin b → ℝ) :
    (∑ i, ∑ j, g i j) = (b : ℝ)^2 * mean b (fun i => mean b (g i)) := by
  simp only [mean, ← sum_div]
  field_simp

theorem child_max (A : Board u) (η : ℝ) (hb : 0 < b) :
    ∃ h : Axis u → Axis u → ℝ,
      (∀ X Y i j, density A η (cut b X i) (cut b Y j) ≤ h X Y) ∧
      ∀ X Y, ∃ i j, h X Y = density A η (cut b X i) (cut b Y j) := by
  have z : Fin b := ⟨0,hb⟩
  let f (X Y : Axis u) (p : Fin b × Fin b) := density A η (cut b X p.1) (cut b Y p.2)
  have ex (X Y : Axis u) := exists_max_image univ (f X Y) ⟨(z,z),mem_univ _⟩
  choose a ha using ex
  exact ⟨fun X Y => f X Y (a X Y),
    fun X Y i j => (ha X Y).2 (i,j) (mem_univ _),
    fun X Y => ⟨(a X Y).1, (a X Y).2, rfl⟩⟩

theorem child_bound (hb : 0 < b) (A : Board u) {η h : ℝ} (he : 0 < η) (he' : η < 1)
    (hi : b ∣ I.card) (hj : b ∣ J.card)
    (hh : ∃ i j, h = density A η (cut b I i) (cut b J j)) :
    h ≤ 2*density A η I J + (b : ℝ)^2 *
      (mean b (fun i => mean b (fun j => phi (density A η (cut b I i) (cut b J j))))
        - phi (density A η I J)) := by
  obtain ⟨i,j,rfl⟩ := hh
  let g (r c : Fin b) := density A η (cut b I r) (cut b J c)
  have hs : (∑ r, ∑ c, g r c) = (b : ℝ)^2 * density A η I J := by
    rw [mean_expand hb]
    simp only [g, cut_col hb hj, cut_row hb hi]
  have H (X Y : Axis u) := he.trans_le (density_range A he' X Y).1
  have hx := max_child g (H _ _) (fun _ _ => H _ _) hs i j
  rw [mean_expand hb (fun p q => phi (g p q)), ← mul_sub] at hx
  exact hx

theorem level_bound (hb : 0 < b) (A : Board u) {η : ℝ} (he : 0 < η) (he' : η < 1)
    (hi : I.Nonempty ∧ b^(T+d) ∣ I.card) (hj : J.Nonempty ∧ b^(T+d) ∣ J.card)
    (h : Axis u → Axis u → ℝ) (hh : ∀ X Y, ∃ i j, h X Y = density A η (cut b X i) (cut b Y j))
    {i j : ℕ} (hri : i < T) (hcj : j < T) :
    pair b I J i j h ≤ 2 * density A η I J + (b:ℝ)^2 *
      (pair b I J (i+1) (j+1) (fun X Y => phi (density A η X Y)) -
       pair b I J i j (fun X Y => phi (density A η X Y))) := by
  let f (X Y : Axis u) := phi (density A η X Y)
  let g (X Y : Axis u) := mean b (fun r => mean b (fun c => f (cut b X r) (cut b Y c)))
  rw [pair_next, ← pair_density hb A η hi hj hri.le hcj.le]
  rw [← pair_sub b i j I J g f, ← pair_mul b i j I J 2 (density A η),
    ← pair_mul b i j I J ((b : ℝ)^2) (fun X Y => g X Y - f X Y),
    ← pair_add b i j I J (fun X Y => 2 * density A η X Y)
      (fun X Y => (b : ℝ)^2 * (g X Y - f X Y))]
  unfold pair E
  apply sum_le_sum
  intro X _
  rcases (law_nonneg b i I X).eq_or_lt with hX|hX
  · simp [← hX]
  apply mul_le_mul_of_nonneg_left _ hX.le
  apply sum_le_sum
  intro Y _
  rcases (law_nonneg b j J Y).eq_or_lt with hY|hY
  · simp [← hY]
  exact mul_le_mul_of_nonneg_left
    (child_bound hb A he he' (law_dvd hb hi.1 hi.2 hri hX) (law_dvd hb hj.1 hj.2 hcj hY)
      (hh X Y)) hY.le

end Maximal.Window
