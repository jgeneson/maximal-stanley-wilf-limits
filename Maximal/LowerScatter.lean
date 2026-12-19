module

public import Maximal.LowerDensity
public import Maximal.TransferLimitsJoin

@[expose] public section

noncomputable section
open Finset
namespace Maximal.Lower
open scoped Classical

/-! A large limit follows from a contained pattern with few repeated differences. -/

variable {n k s D : ℕ} {Q : Pattern n} {P : Pattern k}

def difference (Q : Pattern n) (e : Fin n × Fin n) : ℤ × ℤ :=
  ((e.1.val:ℤ) - e.2.val, ((Q e.1).val:ℤ) - (Q e.2).val)

def BoundedDifferences (Q : Pattern n) (D : ℕ) :=
  ∀ z, #((univ : Finset (Fin n × Fin n)).filter
    (fun e => e.1 ≠ e.2 ∧ difference Q e = z)) ≤ D

def band (s : ℕ) (i : Fin n) := i.val/s

def index (Q : Pattern n) (s : ℕ) (i : Fin n) := (band s i,band s (Q i))

def collisions (Q : Pattern n) (s : ℕ) :=
  (univ : Finset (Fin n × Fin n)).filter fun e =>
    e.1 ≠ e.2 ∧ index Q s e.1 = index Q s e.2

/-- Choose the first point in row order in each occupied cell. -/
def firstInCell (Q : Pattern n) (s : ℕ) (i : Fin n) : Fin n :=
  (univ.filter fun j => index Q s j = index Q s i).min'
    ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

lemma first_index (Q : Pattern n) (s : ℕ) (i : Fin n) :
    index Q s (firstInCell Q s i) = index Q s i :=
  (mem_filter.mp (min'_mem (univ.filter fun j => index Q s j = index Q s i)
    ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩)).2

/-- Each remaining point is paired with the first point of its cell. -/
def otherPairs (Q : Pattern n) (s : ℕ) :=
  (univ.filter fun i => i ≠ firstInCell Q s i).image fun i => (i,firstInCell Q s i)

lemma otherPairs_card (Q : Pattern n) (s : ℕ) :
    #(cells Q (band s) (band s)) + #(otherPairs Q s) = n := by
  let A := univ.filter fun i => i = firstInCell Q s i
  have same {i j : Fin n} (e : index Q s i = index Q s j) :
      firstInCell Q s i = firstInCell Q s j := by
    unfold firstInCell
    simp only [e]
  have ha : #(cells Q (band s) (band s)) = A.card := by
    have h : A.image (index Q s) = cells Q (band s) (band s) := by
      ext z
      constructor
      · intro hz
        obtain ⟨i,_,rfl⟩ := mem_image.mp hz
        exact mem_image_of_mem _ (mem_univ i)
      intro hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨firstInCell Q s i,mem_filter.mpr
        ⟨mem_univ _,(same (first_index Q s i)).symm⟩,first_index Q s i⟩
    rw [← h]
    exact card_image_of_injOn fun i hi j hj e =>
      (mem_filter.mp hi).2.trans ((same e).trans (mem_filter.mp hj).2.symm)
  rw [ha,otherPairs,card_image_of_injective _ (fun _ _ he => (Prod.mk.inj he).1)]
  simpa only [A,ne_eq,card_univ,Fintype.card_fin] using
    card_filter_add_card_filter_not (s:=univ) (fun i => i = firstInCell Q s i)

lemma otherPairs_subset (Q : Pattern n) (s : ℕ) : otherPairs Q s ⊆ collisions Q s := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2,(first_index Q s i).symm⟩

lemma loss_bound (Q : Pattern n) (s : ℕ) (_hn : 0 < n) :
    n ≤ #(cells Q (band s) (band s)) + #(collisions Q s) :=
  (otherPairs_card Q s).ge.trans (Nat.add_le_add_left (card_le_card (otherPairs_subset Q s)) _)

lemma band_close (hs : 1 ≤ s) {i j : Fin n} (he : band s i = band s j) :
    (i.val:ℤ) - j.val ∈ Icc (-(s:ℤ)) (s:ℤ) := by
  have hi := Nat.div_add_mod i.val s
  have hj := Nat.div_add_mod j.val s
  unfold band at he
  rw [he] at hi
  have ai := Nat.mod_lt i.val hs
  have aj := Nat.mod_lt j.val hs
  rw [mem_Icc]
  omega

lemma pairs_bound (hs : 1 ≤ s) (hd : BoundedDifferences Q D)
    {U : Finset (Fin n × Fin n)} (hu : U ⊆ collisions Q s) :
    U.card ≤ D * (3*s)^2 := by
  let I := Icc (-(s:ℤ)) (s:ℤ)
  have hc : I.card ≤ 3*s := by
    unfold I
    rw [Int.card_Icc]
    omega
  have h₁ : U.card ≤ D * #(I ×ˢ I) := by
    apply card_le_mul_card_image_of_maps_to (f:=difference Q)
    · intro e he
      have eq := (mem_filter.mp (hu he)).2.2
      exact mem_product.mpr ⟨band_close hs (Prod.mk.inj eq).1,band_close hs (Prod.mk.inj eq).2⟩
    intro z _
    refine le_trans (card_le_card ?_) (hd z)
    intro e he
    obtain ⟨hi,hz⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hu hi)).2.1,hz⟩
  rw [card_product] at h₁
  rw [sq]
  exact h₁.trans (Nat.mul_le_mul_left D (Nat.mul_le_mul hc hc))

lemma collision_bound (hs : 1 ≤ s) (hd : BoundedDifferences Q D) :
    #(collisions Q s) ≤ D * (3*s)^2 :=
  pairs_bound hs hd (Finset.Subset.refl _)

lemma band_count (hn : s ≤ n) :
    #(univ.image (band (n:=n) s)) * s ≤ 2*n := by
  have he : univ.image (band (n:=n) s) ⊆ range (n/s+1) := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le))
  have h := card_le_card he
  rw [card_range] at h
  have h' := Nat.mul_le_mul_right s h
  rw [Nat.add_mul,Nat.one_mul] at h'
  have := Nat.div_mul_le_self n s
  omega

lemma scatter_cells (hs : 1 ≤ s) (_hn : 0 < n) (hd : BoundedDifferences Q D)
    (hb : 18*D*s^2 ≤ n) : n ≤ 2*#(cells Q (band s) (band s)) := by
  have e := otherPairs_card Q s
  have h := pairs_bound hs hd (otherPairs_subset Q s)
  nlinarith

open Real Filter

/-- For bands of width s, at least half of the points occupy distinct cells
when 18 D s² ≤ n. The number of bands on either axis is at most 2n/s. -/
theorem scattered_density (hd : 1 ≤ D) (hq : BoundedDifferences Q D)
    (hs : 1 ≤ s) (hb : 18*D*s^2 ≤ n) :
    (s:ℝ) / 8 ≤ density Q := by
  have hsn : s ≤ n := by nlinarith [Nat.mul_le_mul_right (s^2) hd]
  have hn : 0 < n := by omega
  have hz := scatter_cells hs hn hq hb
  have hj := band_count hsn
  have hf : Monotone (band (n:=n) s) := fun _ _ h => Nat.div_le_div_right h
  have hp : 0 < #(univ.image (band (n:=n) s)) :=
    card_pos.mpr ⟨_,mem_image_of_mem _ (mem_univ ⟨0,hn⟩)⟩
  refine le_trans ?_ (ratio_le_density hf hf)
  unfold ratio
  rw [le_div_iff₀ (by positivity)]
  have hj' : (#(univ.image (band (n:=n) s)):ℝ)*s ≤ 2*n := by exact_mod_cast hj
  have hz' : (n:ℝ) ≤ 2*#(cells Q (band s) (band s)) := by exact_mod_cast hz
  linarith

/-- Every board or permutation avoiding Q avoids any P that contains Q. -/
theorem contained_limits (hk : 2 ≤ k) (hn : 2 ≤ n) (he : Contains (graph P) Q) :
    FH Q ≤ FH P ∧ SW Q ≤ SW P := by
  constructor
  · refine csSup_le ⟨_,0,∅,avoids_smaller (by omega) _ _,rfl⟩ ?_
    rintro _ ⟨u,A,ha,rfl⟩
    exact FH_ge_card hk (fun hh => ha (subpattern hh he))
  · refine csSup_le ⟨_,1,by norm_num,rfl⟩ ?_
    rintro _ ⟨u,hu,rfl⟩
    have hsub : avoid Q u ⊆ avoid P u := by
      intro T ht
      exact mem_filter.mpr ⟨mem_univ _, fun hh => (mem_filter.mp ht).2 (subpattern hh he)⟩
    exact (rpow_le_rpow (by positivity) (by exact_mod_cast card_le_card hsub)
      (by positivity)).trans (SW_ge_count hk hu)

/-- Use the largest integer s with 18 D s² ≤ n. The logarithms of both
limits are bounded below by a constant times this s once it is large. -/
theorem scattered_lower (hk : 2 ≤ k) (hd : 1 ≤ D) (hq : BoundedDifferences Q D)
    (he : Contains (graph P) Q)
    (hs : 49152 < ⌊√((n:ℝ)/(18*D))⌋₊) :
    (⌊√((n:ℝ)/(18*D))⌋₊:ℝ)/49152 ≤ min (log (FH P)) (log (SW P)) := by
  let s := ⌊√((n:ℝ)/(18*D))⌋₊
  have hbig : 49152 < s := hs
  have hb : 18*D*s^2 ≤ n := by
    have hl : (s:ℝ) ≤ √((n:ℝ)/(18*D)) := Nat.floor_le (sqrt_nonneg _)
    have ha := (le_sqrt (by positivity) (by positivity)).mp hl
    rw [le_div_iff₀ (by positivity),mul_comm] at ha
    exact_mod_cast ha
  have hn : 2 ≤ n := by nlinarith [Nat.mul_le_mul_right (s^2) hd]
  have hdens := scattered_density hd hq (show 1 ≤ s by omega) hb
  have hlog := hdens.trans (density_le_log Q hn)
  have hbig' : (49152:ℝ) < s := by exact_mod_cast hbig
  have hlo : (s:ℝ)/49152 ≤ min (log (FH Q)) (log (SW Q)) := by
    rcases le_total 1 (min (log (FH Q)) (log (SW Q))) with h|h
    · rw [max_eq_right h] at hlog
      linarith
    · rw [max_eq_left h] at hlog
      linarith
  obtain ⟨hf,hl⟩ := contained_limits hk hn he
  exact hlo.trans (min_le_min
    (log_le_log (zero_lt_one.trans_le (FH_one hn Q)) hf)
    (log_le_log (zero_lt_one.trans_le (SW_one hn Q)) hl))

theorem scattered_finite {h : ℕ} (hk : 2 ≤ k) (hh : 2 ≤ h) (hd : 1 ≤ D)
    (hq : BoundedDifferences Q D) (he : Contains (graph P) Q)
    (hn : 2^36*D*h^2 ≤ n) : (h:ℝ) * log 2 ≤ min (log (FH P)) (log (SW P)) := by
  have hs : 49152*h ≤ ⌊√((n:ℝ)/(18*D))⌋₊ := by
    apply Nat.le_floor
    rw [le_sqrt (by positivity) (by positivity),le_div_iff₀ (by positivity)]
    have h' : (2:ℝ)^36*D*h^2 ≤ n := by exact_mod_cast hn
    push_cast
    nlinarith [show 0 ≤ (D:ℝ)*h^2 by positivity]
  refine le_trans ?_ (scattered_lower hk hd hq he (by omega))
  have hs' : 49152*(h:ℝ) ≤ ⌊√((n:ℝ)/(18*D))⌋₊ := by exact_mod_cast hs
  nlinarith [Real.log_two_lt_d9]

/-- The even positions of P carry Q. The other n positions are unrestricted. -/
def onEven (Q : Pattern n) (P : Pattern (2*n)) :=
  ∀ i : Fin n, (P ⟨2*i.val+1,by omega⟩).val = 2*(Q i).val+1

lemma onEven.contains {P : Pattern (2*n)} (he : onEven Q P) : Contains (graph P) Q := by
  let r : Fin n → Fin (2*n) := fun i => ⟨2*i.val+1,by omega⟩
  have hr : StrictMono r := fun i j hij => by
    show 2*i.val+1 < 2*j.val+1
    omega
  refine ⟨r,r,hr,hr,fun i => mem_image.mpr ⟨r i,mem_univ _,Prod.ext rfl ?_⟩⟩
  exact Fin.ext (he i)

lemma scattered_order {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) (hn : 1 ≤ n)
    (hD : (D:ℝ) ≤ (n:ℝ)^ε) (hlarge : (2:ℝ)^42 ≤ (n:ℝ)^ε) :
    ∃ h : ℕ, 2 ≤ h ∧ (2*n:ℝ)^(1/2-ε) ≤ (h:ℝ)*log 2 ∧ 2^36*D*h^2 ≤ n := by
  let α := 1/2-ε
  have ha : 0 ≤ α := by unfold α;linarith
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  let y := (2*n:ℝ)^α
  have hy : 1 ≤ y := Real.one_le_rpow (by linarith) ha
  let h := ⌈2*y⌉₊
  have h₁ : 2*y ≤ (h:ℝ) := Nat.le_ceil _
  have h₂ : (h:ℝ) < 2*y+1 := Nat.ceil_lt_add_one (by linarith)
  have h₃ : y ≤ 2*(n:ℝ)^α := by
    unfold y
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) np.le]
    have a : (2:ℝ)^α ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
        (show α ≤ 1 by unfold α;linarith)
    exact mul_le_mul_of_nonneg_right a (by positivity)
  have h₄ : (h:ℝ) ≤ 6*(n:ℝ)^α := by linarith
  have hh : 2 ≤ h := by exact_mod_cast (show (2:ℝ) ≤ h by linarith)
  refine ⟨h,hh,show y ≤ (h:ℝ)*log 2 by nlinarith [log_two_gt_d9],?_⟩
  have e : (2:ℝ)^36*D*h^2 ≤ n := by
    calc
      _ ≤ (2:ℝ)^36*(n:ℝ)^ε*(6*(n:ℝ)^α)^2 := by gcongr
      _ = 2^36*36*((n:ℝ)^ε*((n:ℝ)^α*(n:ℝ)^α)) := by ring
      _ ≤ (n:ℝ)^ε*((n:ℝ)^ε*((n:ℝ)^α*(n:ℝ)^α)) :=
        mul_le_mul_of_nonneg_right (le_trans (by norm_num) hlarge) (by positivity)
      _ = (n:ℝ) := by
        rw [← Real.rpow_add np, ← Real.rpow_add np, ← Real.rpow_add np,
          show ε+(ε+(α+α))=1 by unfold α;ring, Real.rpow_one]
  exact_mod_cast e

theorem scattered {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∀ᶠ n : ℕ in atTop, ∀ (Q : Pattern n) (P : Pattern (2*n)) (D : ℕ), 1 ≤ D →
      (D:ℝ) ≤ (n:ℝ)^ε → BoundedDifferences Q D → onEven Q P →
      (2*n:ℝ)^(1/2-ε) ≤ min (log (FH P)) (log (SW P)) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,ht.eventually (eventually_ge_atTop ((2:ℝ)^42))]
    with n hn hn' Q P D hd hD hq he
  obtain ⟨h,hh,hl,hb⟩ := scattered_order hε hε' hn hD hn'
  exact hl.trans (scattered_finite (by omega) hh hd hq he.contains hb)

end Maximal.Lower
