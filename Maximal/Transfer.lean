module

public import Maximal.Basic

@[expose] public section

/-! Density transfer for permutation matrices, after Cibulka and Kynčl, Section 3.
We allow a larger block size so that an induction absorbs the final partial blocks. -/
noncomputable section
open Finset
namespace Maximal
namespace Transfer
variable {k n m u : ℕ} {η : ℝ} {A : Board n} {P : Pattern k}

/-- Ordered rows need not cover the ambient matrix. -/
def Ordered (X : Fin m → Finset (Fin n)) : Prop :=
  ∀ ⦃i j⦄, i < j → ∀ ⦃a b⦄, a ∈ X i → b ∈ X j → a < b

def cols (A : Board n) (X Y : Finset (Fin n)) : Finset (Fin n) :=
  Y.filter fun y => ∃ x ∈ X, (x,y) ∈ A

private lemma trim {α : Type} [DecidableEq α] (U : Finset α) (f : α → ℝ)
    (d : ℝ) (hu : u ≤ U.card) (h : d * U.card ≤ ∑ x ∈ U, f x) :
    ∃ V ⊆ U, V.card = u ∧ d * V.card ≤ ∑ x ∈ V, f x := by
  induction U using Finset.strongInductionOn
  · rename_i U ih
    rcases hu.eq_or_lt with he|he
    · exact ⟨U, Subset.rfl, he.symm, h⟩
    have hn : U.Nonempty := card_pos.mp (by omega)
    obtain ⟨b,hb,hmin⟩ := U.exists_min_image f hn
    have hec : (U.card : ℝ) = ((U.erase b).card : ℝ) + 1 := by
      exact_mod_cast (show U.card = (U.erase b).card + 1 by rw [card_erase_of_mem hb]; omega)
    have hh : d * (U.erase b).card ≤ ∑ x ∈ U.erase b, f x := by
      by_cases hb' : f b ≤ d
      · rw [hec, ← sum_erase_add _ f hb] at h
        linarith
      · calc
          _ = ∑ _ ∈ U.erase b, d := by simp [mul_comm]
          _ ≤ _ := sum_le_sum fun x hx => (le_of_not_ge hb').trans (hmin x (mem_of_mem_erase hx))
    obtain ⟨V,hV,hc,hf⟩ := ih _ (erase_ssubset hb) (by rw [card_erase_of_mem hb]; omega) hh
    exact ⟨V, hV.trans (erase_subset _ _), hc, hf⟩

lemma dense (hf : Forces P u η) (X : Fin u → Finset (Fin n)) (hX : Ordered X)
    (Y : Finset (Fin n)) (hY : u ≤ Y.card)
    (h : ∀ i, (1-η) * Y.card ≤ ((cols A (X i) Y).card : ℝ)) : Contains A P := by
  let f (y : Fin n) : ℝ := ∑ i, if y ∈ cols A (X i) Y then (1:ℝ) else 0
  have hsum : ((1-η) * u) * Y.card ≤ ∑ y ∈ Y, f y := by
    unfold f
    rw [sum_comm]
    calc
      _ = ∑ _ : Fin u, (1-η) * Y.card := by simp; ring
      _ ≤ _ := sum_le_sum fun i _ => by
        rw [sum_boole, filter_mem_eq_inter, cols, inter_eq_right.mpr (filter_subset _ _)]
        exact h i
  obtain ⟨V, _, hc, hV⟩ := trim Y f ((1-η)*u) hY hsum
  let c := V.orderEmbOfFin hc
  let B : Board u := univ.filter fun z => c z.2 ∈ cols A (X z.1) Y
  have hd : (1-η)*(u:ℝ)^2 ≤ B.card := by
    have hs : ∑ y ∈ V, f y = (B.card : ℝ) := by
      calc
        _ = ∑ y, f (c y) := by
          rw [← sum_image c.injective.injOn, image_orderEmbOfFin_univ]
        _ = _ := by
          unfold f B
          rw [sum_comm, card_filter, Fintype.sum_prod_type]
          simp
    rw [hs,hc] at hV
    convert hV using 1
    ring
  obtain ⟨r,s,hr,hs,hm⟩ := hf B hd
  have hh : ∀ i, ∃ x ∈ X (r i), (x,c (s (P i))) ∈ A := fun i =>
    (mem_filter.mp (mem_filter.mp (hm i)).2).2
  choose x hx he using hh
  exact ⟨x,c ∘ s, fun i j hij => hX (hr hij) (hx i) (hx j), c.strictMono.comp hs, he⟩


private lemma chunk_lt {i i' : Fin u} (h : i < i') (j j' : Fin m) :
    finProdFinEquiv (i,j) < finProdFinEquiv (i',j') := by
  change j.val + m * i.val < j'.val + m * i'.val
  have h' := Nat.mul_le_mul_left m (show i.val + 1 ≤ i'.val from h)
  rw [Nat.mul_add, Nat.mul_one] at h'
  omega

/-- Grouping consecutive rows repeatedly forces their joint support to expand. -/
lemma growth (hf : Forces P u η) (ha : ¬ Contains A P) (hu : 2 ≤ u)
    (hη : 0 < η) (hη' : η ≤ 1/4) (r : ℕ)
    (X : Fin (u^r) → Finset (Fin n)) (hX : Ordered X) (Y : Finset (Fin n))
    (h : ∀ i, u ≤ (cols A (X i) Y).card) :
    (u:ℝ) ≤ (1-η)^r * Y.card := by
  induction r generalizing Y with
  | zero =>
    simp only [pow_zero, one_mul]
    exact_mod_cast (h ⟨0,by simp⟩).trans (card_le_card (filter_subset _ _))
  | succ r ih =>
    revert X
    rw [pow_succ' u]
    intro X hX h
    let Z (i : Fin u) (j : Fin (u^r)) := X (finProdFinEquiv (i,j))
    let W (i : Fin u) := univ.biUnion (Z i)
    have ho : Ordered W := by
      intro i i' hii a b ha' hb'
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp ha'
      obtain ⟨j',_,hj'⟩ := mem_biUnion.mp hb'
      exact hX (chunk_lt hii j j') hj hj'
    have hpos : 0 < u := by omega
    have hY : u ≤ Y.card :=
      (h ⟨0,by positivity⟩).trans (card_le_card (filter_subset _ _))
    by_contra! hbad
    apply ha
    apply dense hf W ho Y hY
    intro i
    have hoi : Ordered (Z i) := by
      intro j j' hj x y hx hy
      refine hX (i := finProdFinEquiv (i,j)) (j := finProdFinEquiv (i,j')) ?_ hx hy
      change j.val + (u^r)*i.val < j'.val + (u^r)*i.val
      exact Nat.add_lt_add_right hj _
    have hi := ih (Z i) hoi (cols A (W i) Y) (by
      intro j
      refine (h (finProdFinEquiv (i,j))).trans (card_le_card ?_)
      intro y hy
      obtain ⟨hy',x,hx,hxy⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hy',x,mem_biUnion.mpr
        ⟨j,mem_univ _,hx⟩,hxy⟩,x,hx,hxy⟩)
    have hq : 0 < (1-η)^r := pow_pos (by linarith) r
    rw [pow_succ, mul_assoc] at hbad
    exact le_of_lt (lt_of_mul_lt_mul_left (hbad.trans_le hi) hq.le)

/-- A bound on the number of row intervals with many occupied columns. -/
lemma wide (hf : Forces P u η) (ha : ¬ Contains A P) (hu : 2 ≤ u)
    (hη : 0 < η) (hη' : η ≤ 1/4) (r t : ℕ)
    (hr : (1 - η)^r * (t:ℝ) < u)
    (X : Fin m → Finset (Fin n)) (hX : Ordered X) (Y : Finset (Fin n)) (hY : Y.card ≤ t) :
    (univ.filter fun i => u ≤ (cols A (X i) Y).card).card ≤ u^r := by
  by_contra! hb
  obtain ⟨Z,hZ,hc⟩ := exists_subset_card_eq hb.le
  refine (growth hf ha hu hη hη' r (X ∘ Z.orderEmbOfFin hc) ?_ Y ?_).not_gt ?_
  · exact fun _ _ hij => hX ((Z.orderEmbOfFin hc).strictMono hij)
  · exact fun i => (mem_filter.mp (hZ (Z.orderEmbOfFin_mem hc i))).2
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by exact_mod_cast hY)
      (pow_nonneg (by linarith) _)) hr

def trans (A : Board n) : Board n := A.image Prod.swap

@[simp] lemma mem_trans (i j : Fin n) : (i,j) ∈ trans A ↔ (j,i) ∈ A := by
  simp [trans, Prod.swap_eq_iff_eq_swap]

@[simp] lemma trans_trans (A : Board n) : trans (trans A) = A := by
  ext ⟨i,j⟩
  simp

@[simp] lemma card_trans (A : Board n) : (trans A).card = A.card :=
  card_image_of_injective _ Prod.swap_injective

lemma trans_contains (h : Contains A P) : Contains (trans A) P.symm := by
  obtain ⟨r,c,hr,hc,h⟩ := h
  exact ⟨c,r,hc,hr,fun i => (mem_trans _ _).mpr (by simpa using h (P.symm i))⟩

lemma trans_forces (h : Forces P u η) : Forces P.symm u η := by
  intro B hB
  simpa using trans_contains (h (trans B) (by simpa))

def down (A : Board n) (q : Fin n → Fin m) : Board m :=
  A.image fun z => (q z.1,q z.2)

lemma down_avoid (ha : ¬ Contains A P) {q : Fin n → Fin m} (hq : Monotone q) :
    ¬ Contains (down A q) P := by
  rintro ⟨r,c,hr,hc,hd⟩
  have he : ∀ i, ∃ x y, (x,y) ∈ A ∧ q x = r i ∧ q y = c (P i) := by
    intro i
    obtain ⟨⟨x,y⟩,hm,he⟩ := mem_image.mp (hd i)
    exact ⟨x,y,hm,congrArg Prod.fst he,congrArg Prod.snd he⟩
  choose x y hm hx hy using he
  apply ha
  refine ⟨x,y ∘ P.symm,?_,?_,fun i => by simp [hm]⟩
  · exact fun i j h => hq.reflect_lt (by rw [hx,hx]; exact hr h)
  · exact fun i j h => hq.reflect_lt (by simpa [hy] using hc h)

def cut (q : Fin n → Fin m) (i : Fin m) : Finset (Fin n) := univ.filter (q · = i)

lemma cut_ordered {q : Fin n → Fin m} (hq : Monotone q) : Ordered (cut q) := by
  intro i j hij x y hx hy
  apply hq.reflect_lt
  rwa [(mem_filter.mp hx).2,(mem_filter.mp hy).2]

def block (A : Board n) (q : Fin n → Fin m) (i j : Fin m) : Board n :=
  A.filter fun z => (q z.1, q z.2) = (i,j)

lemma block_le (A : Board n) (q : Fin n → Fin m) (i j : Fin m) :
    (block A q i j).card ≤
      (cols (trans A) (cut q j) (cut q i)).card * (cols A (cut q i) (cut q j)).card := by
  rw [← card_product]
  apply card_le_card
  rintro ⟨x,y⟩ hz
  obtain ⟨hm,hx⟩ := mem_filter.mp hz
  obtain ⟨hxi,hyj⟩ : q x = i ∧ q y = j := Prod.mk.inj hx
  have hi : x ∈ cut q i := mem_filter.mpr ⟨mem_univ _,hxi⟩
  have hj : y ∈ cut q j := mem_filter.mpr ⟨mem_univ _,hyj⟩
  exact mem_product.mpr ⟨mem_filter.mpr ⟨hi,y,hj,(mem_trans _ _).mpr hm⟩,
    mem_filter.mpr ⟨hj,x,hi,hm⟩⟩

def excess (A : Board n) (q : Fin n → Fin m) (i j : Fin m) (u t : ℕ) : ℕ :=
  if u ≤ (cols A (cut q i) (cut q j)).card then t^2 else 0

lemma excess_le (hf : Forces P u η) (ha : ¬ Contains A P) (hu : 2 ≤ u)
    (hη : 0 < η) (hη' : η ≤ 1/4) (r t : ℕ)
    (hr : (1 - η)^r * (t:ℝ) < u)
    (q : Fin n → Fin m) (hq : Monotone q) (hs : ∀ i, (cut q i).card ≤ t) :
    (∑ i, ∑ j, excess A q i j u t) ≤ m * (u^r * t^2) := by
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : Fin m, u^r * t^2 := sum_le_sum fun j _ => by
      unfold excess
      rw [← sum_filter, sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (wide hf ha hu hη hη' r t hr _ (cut_ordered hq) _ (hs j))
    _ = _ := by simp

lemma recurrence (hf : Forces P u η) (ha : ¬ Contains A P) (hu : 2 ≤ u)
    (hη : 0 < η) (hη' : η ≤ 1/4) (r t : ℕ)
    (hr : (1 - η)^r * (t:ℝ) < u)
    (q : Fin n → Fin m) (hq : Monotone q) (hs : ∀ i, (cut q i).card ≤ t) :
    A.card ≤ (down A q).card * u^2 + 2 * m * (u^r * t^2) := by
  have htr : ¬ Contains (trans A) P.symm := fun h => ha (by simpa using trans_contains h)
  have hb (i j : Fin m) : (block A q i j).card ≤
      (if (i,j) ∈ down A q then u^2 else 0) + excess A q i j u t + excess (trans A) q j i u t := by
    by_cases hd : (i,j) ∈ down A q
    · simp only [hd, ↓reduceIte]
      refine (block_le A q i j).trans ?_
      have htA : (cols A (cut q i) (cut q j)).card ≤ t :=
        (card_le_card (filter_subset _ _)).trans (hs j)
      have htB : (cols (trans A) (cut q j) (cut q i)).card ≤ t :=
        (card_le_card (filter_subset _ _)).trans (hs i)
      have htt := Nat.mul_le_mul htB htA
      unfold excess
      rw [sq, sq]
      split_ifs with h1 h2 h3
      · omega
      · omega
      · omega
      · exact (Nat.mul_le_mul (le_of_not_ge h3) (le_of_not_ge h1)).trans (by omega)
    · have hz : block A q i j = ∅ := eq_empty_iff_forall_notMem.mpr fun z h =>
        hd (mem_image.mpr ⟨z,(mem_filter.mp h).1,(mem_filter.mp h).2⟩)
      simp [hz]
  have hd : (∑ i : Fin m, ∑ j : Fin m, if (i,j) ∈ down A q then u^2 else 0)
      = (down A q).card * u^2 := by
    change (∑ i, ∑ j, (fun z => if z ∈ down A q then u^2 else 0) (i,j)) = _
    rw [← Fintype.sum_prod_type (fun z => if z ∈ down A q then u^2 else 0), ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul]
  have he : A.card = ∑ i : Fin m, ∑ j : Fin m, (block A q i j).card := by
    rw [card_eq_sum_card_fiberwise (f := fun z => (q z.1,q z.2)) (t := univ)
      (by intro a _; exact mem_univ _), Fintype.sum_prod_type]
    rfl
  rw [he]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => hb i j).trans ?_
  simp only [sum_add_distrib, hd]
  rw [sum_comm (f := fun i j => excess (trans A) q j i u t)]
  have h1 := excess_le hf ha hu hη hη' r t hr q hq hs
  have h2 := excess_le (trans_forces hf) htr hu hη hη' r t hr q hq hs
  rw [mul_assoc 2]
  omega

/-- Divide into intervals of length at most t. -/
lemma divide {n t : ℕ} (ht : 0 < t) (hn : t ≤ n) :
    ∃ m, m * t ≤ 2 * n ∧ ∃ q : Fin n → Fin m, Monotone q ∧ ∀ i, (cut q i).card ≤ t := by
  have cover : n ≤ t * (n ⌈/⌉ t) := (ceilDiv_le_iff_le_mul ht).mp le_rfl
  let q (x : Fin n) : Fin (n ⌈/⌉ t) :=
    ⟨x.val/t, (Nat.div_lt_iff_lt_mul ht).mpr (by rw [Nat.mul_comm]; exact x.isLt.trans_le cover)⟩
  refine ⟨n ⌈/⌉ t,?_,q,fun _ _ h => Nat.div_le_div_right h,?_⟩
  · rw [Nat.ceilDiv_eq_add_pred_div]
    exact (Nat.div_mul_le_self _ _).trans (by omega)
  · intro i
    let r (x : Fin n) : Fin t := ⟨x.val % t,Nat.mod_lt _ ht⟩
    have hr : Set.InjOn r ↑(cut q i) := by
      intro x hx y hy h
      have hs : x.val / t = y.val / t := congrArg Fin.val
        ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm : q x = q y)
      have hh : x.val % t = y.val % t := congrArg Fin.val h
      apply Fin.ext
      exact (Nat.div_add_mod x.val t).symm.trans
        (by rw [hs,hh]; exact Nat.div_add_mod y.val t)
    rw [← card_image_of_injOn hr]
    simpa using (card_le_univ ((cut q i).image r))

lemma linear (hf : Forces P u η) (hu : 2 ≤ u)
    (hη : 0 < η) (hη' : η ≤ 1/4) (r t : ℕ)
    (hr : (1 - η)^r * (t:ℝ) < u) (ht : 4*u^2 ≤ t)
    (A : Board n) (ha : ¬ Contains A P) :
    A.card ≤ 8 * u^r * t * n := by
  have hu0 : 0 < u := by omega
  have ht4 : 4 ≤ t := by nlinarith [show 1 ≤ u^2 by exact Nat.succ_le_of_lt (by positivity)]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : t ≤ n
    · obtain ⟨m,hm,q,hq,hs⟩ := divide (by omega) hn
      have hmn : m < n := by have := Nat.mul_le_mul_left m ht4; omega
      have hi := ih m hmn _ (down_avoid ha hq)
      refine (recurrence hf ha hu hη hη' r t hr q hq hs).trans ?_
      calc
        _ ≤ (8*u^r*t*m)*u^2 + 2*m*(u^r*t^2) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) _
        _ = u^r*t*m*(2*(4*u^2) + 2*t) := by ring
        _ ≤ u^r*t*m*(2*t + 2*t) := by gcongr
        _ = 4*u^r*t*(m*t) := by ring
        _ ≤ 4*u^r*t*(2*n) := by gcongr
        _ = 8*u^r*t*n := by ring
    · have hp : 1 ≤ u^r := by exact Nat.succ_le_of_lt (by positivity)
      calc
        _ ≤ n*n := by simpa using card_le_univ A
        _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith)

open Real

lemma exp_parameters (hu : 2 ≤ u) (hη : 0 < η) (hη' : η ≤ 1/4) :
    ∃ r : ℕ, (1 - η)^r * ((u^4 : ℕ) : ℝ) < u ∧
      (8:ℝ) * (u:ℝ)^r * (u:ℝ)^4 ≤ exp (100 * (log u)^2 / η) := by
  let r := ⌈4 * log u / η⌉₊
  have hu2 : (2:ℝ) ≤ u := by exact_mod_cast hu
  have hup : (0:ℝ) < u := by linarith
  have hl : (1/2:ℝ) ≤ log u := by
    have he := Real.log_le_log (by norm_num) hu2
    linarith [Real.log_two_gt_d9]
  have hl' : 0 < log u := by linarith
  have hq : 0 < 1 - η := by linarith
  refine ⟨r,?_,?_⟩
  · push_cast
    refine lt_of_le_of_lt ?_ (show (1:ℝ) < u by linarith)
    rw [← Real.log_le_log_iff (by positivity) (by norm_num), log_one,
      log_mul (by positivity) (by positivity), log_pow,log_pow]
    have hr : 4 * log u ≤ (r:ℝ) * η := (div_le_iff₀ hη).mp (Nat.le_ceil _)
    have hlog : log (1-η) ≤ -η := by linarith [log_le_sub_one_of_pos hq]
    push_cast
    linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) r)]
  · apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow]
    have hr : (r:ℝ) < 4 * log u / η + 1 := Nat.ceil_lt_add_one (by positivity)
    have h8 : log 8 ≤ 3 * log u := by
      have he := Real.log_le_log (by norm_num) hu2
      rw [show (8:ℝ) = 2^3 by norm_num, log_pow]
      push_cast
      linarith
    push_cast
    calc
      _ ≤ (4 * log u / η + 8) * log u := by nlinarith
      _ ≤ _ := by
        rw [le_div_iff₀ hη]
        have hle : 8 * η ≤ 96 * log u := by linarith
        field_simp
        nlinarith

end Transfer

open Real
variable {k u : ℕ} {η : ℝ} {P : Pattern k}

/-- Cibulka–Kynčl density transfer with a nonoptimized absolute constant. -/
theorem transfer (hu : 2 ≤ u) (hη : 0 < η) (hη' : η ≤ 1/4) (hf : Forces P u η)
    (n : ℕ) (A : Board n) (ha : ¬ Contains A P) :
    (A.card : ℝ) ≤ exp (100 * (log u)^2 / η) * n := by
  obtain ⟨r,hr,hb⟩ := Transfer.exp_parameters hu hη hη'
  have ht : 4*u^2 ≤ u^4 := by
    calc
      _ ≤ u^2*u^2 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring
  exact le_trans (by exact_mod_cast Transfer.linear hf hu hη hη' r _ hr ht A ha)
    (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg n))
end Maximal
