module

public import Maximal.Transfer

@[expose] public section

/-! A polynomial comparison in the upper direction, by the block counting
argument of Klazar and Cibulka. We allow any uniform bound on matrix weights. -/

noncomputable section
open Finset
namespace Maximal
namespace Transfer
open scoped Classical

variable {k n m : ℕ} {P : Pattern k}

/-- A common bound for every ordered contraction on the two axes. -/
def Sparse (D : ℕ) (A : Board n) : Prop :=
  ∀ m (q : Fin n → Fin m), Monotone q → (down A q).card ≤ D * m

lemma Sparse.downward {A : Board n} {D : ℕ} (h : Sparse D A) {q : Fin n → Fin m}
    (hq : Monotone q) : Sparse D (down A q) := by
  intro p s hs
  simpa [down,image_image, Function.comp_def] using h p (s ∘ q) (hs.comp hq)

lemma Sparse.bound {A : Board n} {D : ℕ} (h : Sparse D A) : A.card ≤ D * n := by
  simpa [down] using h n id monotone_id

def boards (D : ℕ) (n : ℕ) : Finset (Board n) :=
  univ.filter fun A => Sparse D A

@[simp] lemma mem_boards {A : Board n} {D : ℕ} : A ∈ boards D n ↔ Sparse D A := by
  simp [boards]

def lift (q : Fin n → Fin m) (B : Board m) : Board n :=
  B.biUnion fun z => cut q z.1 ×ˢ cut q z.2

lemma subset_lift (q : Fin n → Fin m) (A : Board n) : A ⊆ lift q (down A q) := by
  rintro ⟨x,y⟩ h
  exact mem_biUnion.mpr ⟨(q x,q y),mem_image.mpr ⟨(x,y),h,rfl⟩,
    mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩⟩

lemma lift_le {t : ℕ} {q : Fin n → Fin m} (hs : ∀ i, (cut q i).card ≤ t) (B : Board m) :
    (lift q B).card ≤ B.card * t^2 := by
  unfold lift
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ B, t^2 := sum_le_sum fun z _ => by
      rw [card_product,sq]
      exact Nat.mul_le_mul (hs _) (hs _)
    _ = _ := by simp

/-- Arbitrary avoiding matrices can be counted at constant cost per unit of
the extremal bound, using a division into four by four blocks. -/
lemma board_count (D : ℕ) (hD : 1 ≤ D)
    (n : ℕ) :
    (boards D n).card ≤ 2^(16*D*n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 4 ≤ n
    · obtain ⟨m,hm,q,hq,hs⟩ := divide (by norm_num) hn
      have hmn : m < n := by omega
      have hsub : boards D n ⊆ (boards D m).biUnion (fun B => (lift q B).powerset) := by
        intro A ha
        exact mem_biUnion.mpr ⟨down A q,mem_boards.mpr ((mem_boards.mp ha).downward hq),
          mem_powerset.mpr (subset_lift q A)⟩
      calc
        _ ≤ _ := (card_le_card hsub).trans card_biUnion_le
        _ ≤ ∑ _ ∈ boards D m, 2^(16*D*m) := sum_le_sum fun B hB => by
          rw [card_powerset]
          refine Nat.pow_le_pow_right (by norm_num) ((lift_le hs B).trans ?_)
          have := (mem_boards.mp hB).bound
          nlinarith
        _ = (boards D m).card * 2^(16*D*m) := by simp
        _ ≤ 2^(16*D*m) * 2^(16*D*m) := Nat.mul_le_mul_right _ (ih m hmn)
        _ ≤ _ := by
          rw [← pow_add, ← mul_add]
          exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega))
    · have ht : boards D n ⊆ (univ : Board n).powerset := fun _ _ => mem_powerset.mpr (subset_univ _)
      refine (card_le_card ht).trans ?_
      rw [card_powerset]
      apply Nat.pow_le_pow_right (by norm_num)
      simp
      exact Nat.mul_le_mul_right _ (by omega)

/-- A standard binomial bound. -/
lemma choose_le {a b d : ℕ} (ha : a ≤ d*b) :
    a.choose b ≤ (3*d)^b := by
  have he : (a.choose b : ℝ) ≤ (3*(d:ℝ))^b := by
    calc
      _ ≤ (a:ℝ)^b / (b.factorial:ℝ) := Nat.choose_le_pow_div _ _
      _ ≤ ((d:ℝ)*b)^b / (b.factorial:ℝ) := by
        have ha' : (a:ℝ) ≤ (d:ℝ)*b := by exact_mod_cast ha
        gcongr
      _ = (d:ℝ)^b * ((b:ℝ)^b / (b.factorial:ℝ)) := by rw [mul_pow, mul_div_assoc]
      _ ≤ (d:ℝ)^b * Real.exp b :=
        mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (by positivity) _) (by positivity)
      _ ≤ _ := by
        rw [← mul_one (b:ℝ), Real.exp_nat_mul, mul_comm (3:ℝ),mul_pow]
        have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        gcongr
  exact_mod_cast he

lemma graph_inj : Function.Injective (graph (k:=n)) := by
  intro P Q h
  ext i
  have hm : (i,P i) ∈ graph Q := h ▸ (show (i,P i) ∈ graph P from mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  obtain ⟨j,_,hj⟩ := mem_image.mp hm
  obtain ⟨rfl,he⟩ := Prod.mk.inj hj
  simp [he]

@[simp] lemma graph_card (P : Pattern n) : (graph P).card = n := by
  unfold graph
  rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
  simp

/-- This bound counts both the avoiders of a fixed pattern and patterns
whose contractions have small weight. -/
lemma perm_count (D : ℕ) (hD : 1 ≤ D) (S : Finset (Pattern n))
    (h : ∀ Q ∈ S, Sparse D (graph Q)) :
    S.card ≤ (2^32 * (3 * (2*D^2)))^n := by
  by_cases hn : D ≤ n
  · obtain ⟨m,hm,q,hq,hs⟩ := divide hD hn
    have hsub : S.image graph ⊆
        (boards D m).biUnion fun B => (lift q B).powersetCard n := by
      intro A ha
      obtain ⟨Q,hQ,rfl⟩ := mem_image.mp ha
      exact mem_biUnion.mpr ⟨down (graph Q) q,mem_boards.mpr ((h Q hQ).downward hq),
        mem_powersetCard.mpr ⟨subset_lift q _,graph_card Q⟩⟩
    calc
      _ = (S.image graph).card := (card_image_of_injective _ graph_inj).symm
      _ ≤ _ := (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _ ∈ boards D m, (3 * (2*D^2))^n := sum_le_sum fun B hB => by
        rw [card_powersetCard]
        apply choose_le
        calc
          _ ≤ B.card * D^2 := lift_le hs B
          _ ≤ (D*m) * D^2 := Nat.mul_le_mul_right _ (mem_boards.mp hB).bound
          _ = D^2 * (m * D) := by ring
          _ ≤ D^2 * (2*n) := Nat.mul_le_mul_left _ hm
          _ = _ := by ring
      _ = (boards D m).card * (3 * (2*D^2))^n := by simp
      _ ≤ (2^32)^n * (3 * (2*D^2))^n := by
        refine Nat.mul_le_mul_right _ ((board_count D hD m).trans ?_)
        rw [← pow_mul]
        apply Nat.pow_le_pow_right (by norm_num)
        nlinarith
      _ = _ := (mul_pow _ _ _).symm
  · have hs : S.card ≤ n^n := by
      have hi : Function.Injective (fun Q : Pattern n => (Q : Fin n → Fin n)) :=
        fun _ _ h => Equiv.ext (congrFun h)
      rw [← card_image_of_injective _ hi]
      exact (card_le_univ _).trans (by simp)
    refine hs.trans (Nat.pow_le_pow_left ?_ _)
    nlinarith

end Transfer
open scoped Classical

variable {k : ℕ} {P : Pattern k}

lemma avoid_count (C : ℝ) (hC : 1 ≤ C)
    (H : ∀ n (A : Board n), ¬ Contains A P → (A.card : ℝ) ≤ C * n)
    (n : ℕ) : ((avoid P n).card : ℝ) ≤ ((2:ℝ)^64 * C^2)^n := by
  let D := ⌈C⌉₊
  have hd : C ≤ (D:ℝ) := Nat.le_ceil _
  have hd' : (D:ℝ) ≤ 2*C := by
    have hh : (D:ℝ) < C + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hD : 1 ≤ D := by exact_mod_cast hC.trans hd
  have ha : ∀ Q ∈ avoid P n, Transfer.Sparse D (graph Q) := by
    intro Q hQ m q hq
    have hb : ¬ Contains (graph Q) P := (mem_filter.mp hQ).2
    have he := H _ _ (Transfer.down_avoid hb hq)
    exact_mod_cast he.trans (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg m))
  have hh := Transfer.perm_count D hD _ ha
  calc
    _ ≤ ((2:ℝ)^32 * (3 * (2*(D:ℝ)^2)))^n := by exact_mod_cast hh
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by nlinarith) _

lemma avoid_root (C : ℝ) (hC : 1 ≤ C)
    (H : ∀ n (A : Board n), ¬ Contains A P → (A.card : ℝ) ≤ C * n)
    (n : ℕ) (hn : 0 < n) : ((avoid P n).card : ℝ) ^ ((n : ℝ)⁻¹) ≤ (2:ℝ)^64 * C^2 := by
  exact (Real.rpow_le_rpow (by positivity) (avoid_count C hC H n) (by positivity)).trans_eq
    (Real.pow_rpow_inv_natCast (by positivity) hn.ne')

theorem SW_upper (C : ℝ) (hC : 1 ≤ C)
    (H : ∀ n (A : Board n), ¬ Contains A P → (A.card : ℝ) ≤ C * n) :
    SW P ≤ (2:ℝ)^64 * C^2 := by
  apply csSup_le
  · exact ⟨_,1,by norm_num,rfl⟩
  · rintro _ ⟨n,hn,rfl⟩
    exact avoid_root C hC H n hn

end Maximal
