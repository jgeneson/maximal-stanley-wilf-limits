module

public import Maximal.WindowWalk
public import Maximal.WindowEntropy

@[expose] public section

noncomputable section
open Finset
namespace Maximal.Window
variable {u b T d : ℕ} {I J : Axis u}

def pair (b : ℕ) (I J : Axis u) (i j : ℕ) (f : Axis u → Axis u → ℝ) : ℝ :=
  E b I i (fun X => E b J j (f X))

theorem E_congr (b t : ℕ) (I : Axis u) (f g : Axis u → ℝ)
    (h : ∀ X, 0 < law b I t X → f X = g X) : E b I t f = E b I t g := by
  apply sum_congr rfl
  intro X _
  rcases (law_nonneg b t I X).eq_or_lt with he|hp
  · simp [← he]
  rw [h X hp]

theorem pair_congr (b i j : ℕ) (I J : Axis u) (f g : Axis u → Axis u → ℝ)
    (h : ∀ X Y, 0 < law b I i X → 0 < law b J j Y → f X Y = g X Y) :
    pair b I J i j f = pair b I J i j g := by
  unfold pair
  exact E_congr _ _ _ _ _ fun X hx => E_congr _ _ _ _ _ fun Y hy => h X Y hx hy

theorem pair_mono (b i j : ℕ) (I J : Axis u) (f g : Axis u → Axis u → ℝ)
    (h : ∀ X Y, f X Y ≤ g X Y) : pair b I J i j f ≤ pair b I J i j g := by
  unfold pair E
  exact sum_le_sum fun X _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun Y _ => mul_le_mul_of_nonneg_left (h X Y) (law_nonneg b j J Y))
    (law_nonneg b i I X)

theorem pair_add (b i j : ℕ) (I J : Axis u) (f g : Axis u → Axis u → ℝ) :
    pair b I J i j (fun X Y => f X Y + g X Y)
      = pair b I J i j f + pair b I J i j g := by
  simp only [pair, E, mul_add, sum_add_distrib]

theorem pair_sub (b i j : ℕ) (I J : Axis u) (f g : Axis u → Axis u → ℝ) :
    pair b I J i j (fun X Y => f X Y - g X Y)
      = pair b I J i j f - pair b I J i j g := by
  simp only [pair, E, mul_sub, sum_sub_distrib]

theorem pair_mul (b i j : ℕ) (I J : Axis u) (c : ℝ) (f : Axis u → Axis u → ℝ) :
    pair b I J i j (fun X Y => c * f X Y) = c * pair b I J i j f := by
  simp only [pair, E, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem pair_const (hb : 0 < b) (i j : ℕ) (I J : Axis u) (c : ℝ) :
    pair b I J i j (fun _ _ => c) = c := by
  simp only [pair, E, ← sum_mul, law_sum hb, one_mul]

theorem mean_E (b t : ℕ) (I : Axis u) (f : Axis u → Fin b → ℝ) :
    mean b (fun i => E b I t (fun X => f X i)) =
      E b I t (fun X => mean b (f X)) := by
  unfold mean E
  rw [sum_comm]
  simp only [mul_div_assoc', mul_sum, sum_div]

theorem pair_next (b i j : ℕ) (I J : Axis u) (f : Axis u → Axis u → ℝ) :
    pair b I J (i+1) (j+1) f = pair b I J i j (fun X Y =>
      mean b (fun r => mean b (fun c => f (cut b X r) (cut b Y c)))) := by
  unfold pair
  rw [E_next]
  apply congrArg (E b I i)
  funext X
  simp only [E_next]
  exact mean_E b j J (fun Y r => mean b fun c => f (cut b X r) (cut b Y c))

theorem pair_density (hb : 0 < b) (A : Board u) (η : ℝ)
    (hi : I.Nonempty ∧ b^(T+d) ∣ I.card) (hj : J.Nonempty ∧ b^(T+d) ∣ J.card)
    {i j : ℕ} (hri : i ≤ T) (hcj : j ≤ T) :
    pair b I J i j (density A η) = density A η I J := by
  have axis (X : Axis u) : E b J j (density A η X) = density A η X J := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [E_next]
      apply Eq.trans _ (ih (by omega))
      exact E_congr _ _ _ _ _ fun Y hy =>
        cut_col hb (law_dvd hb hj.1 hj.2 hcj hy) A η X
  unfold pair
  simp only [axis]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [E_next]
    apply Eq.trans _ (ih (by omega))
    exact E_congr _ _ _ _ _ fun X hx =>
      cut_row hb (law_dvd hb hi.1 hi.2 hri hx) A η J

theorem pair_bounds (hb : 0 < b) (A : Board u) {η : ℝ} (he : 0 < η) (he' : η < 1)
    (hi : I.Nonempty ∧ b^(T+d) ∣ I.card) (hj : J.Nonempty ∧ b^(T+d) ∣ J.card)
    {i j : ℕ} (hri : i ≤ T) (hcj : j ≤ T) :
    phi (density A η I J) ≤ pair b I J i j (fun X Y => phi (density A η X Y)) ∧
      pair b I J i j (fun X Y => phi (density A η X Y)) ≤
        Real.log 2 * density A η I J := by
  have H (X Y : Axis u) : 0 < density A η X Y :=
    he.trans_le (density_range A he' X Y).1
  have hm := pair_density hb A η hi hj hri hcj
  constructor
  · -- Jensen's inequality for the independent choices at depths i and j.
    let w (z : Axis u × Axis u) := law b I i z.1 * law b J j z.2
    have hw : ∑ z, w z = 1 := by
      simp only [Fintype.sum_prod_type, w, ← mul_sum, law_sum hb, mul_one]
    have cv : ConvexOn ℝ (Set.Ici 0) phi := Real.convexOn_mul_log
    have h := cv.map_sum_le (p := fun z : Axis u × Axis u => density A η z.1 z.2)
      (fun z _ => show 0 ≤ w z from mul_nonneg (law_nonneg _ _ _ _) (law_nonneg _ _ _ _))
      hw (fun z _ => (H _ _).le)
    simp only [Fintype.sum_prod_type, w, smul_eq_mul, mul_assoc, ← mul_sum] at h
    exact (congrArg phi hm.symm).le.trans h
  have a := pair_mono b i j I J (fun X Y => phi (density A η X Y))
    (fun X Y => Real.log 2 * density A η X Y)
    (fun X Y => by
      rw [phi, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Real.log_le_log (H X Y) (density_range A he' X Y).2) (H X Y).le)
  rwa [pair_mul b i j I J (Real.log 2) (density A η), hm] at a

end Maximal.Window
