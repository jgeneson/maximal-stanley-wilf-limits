module

public import Maximal.TransferUpper

@[expose] public section

/-! Direct Stanley–Wilf lower bounds from the dense avoiding matrices of the
dyadic construction. A greedy matching argument avoids needing a sharp
comparison in the opposite direction. -/

noncomputable section
open Finset
open scoped Classical
namespace Maximal.Transfer

variable {k n m d : ℕ} {P : Pattern k} {A : Board n}

/-- Greedily choose a new column in each of m rows. -/
lemma assignments (Y : Fin m → Finset (Fin n)) (h : ∀ i, d + m ≤ (Y i).card) :
    ∃ V : Finset (Fin m → Fin n), d^m ≤ V.card ∧
      ∀ v ∈ V, Function.Injective v ∧ ∀ i, v i ∈ Y i := by
  induction m with
  | zero =>
    refine ⟨{Fin.elim0},by simp,?_⟩
    exact fun v _ => ⟨Function.injective_of_subsingleton _,fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨T,hT,hY⟩ := ih (fun i => Y i.succ) (by intro i; exact le_trans (by omega) (h i.succ))
    let C (v : Fin m → Fin n) := Y 0 \ univ.image v
    let extend : (Σ _ : Fin m → Fin n, Fin n) → (Fin (m+1) → Fin n) :=
      fun z => Fin.cons z.2 z.1
    have hi : Function.Injective extend := by
      rintro ⟨f,a⟩ ⟨g,b⟩ h
      obtain ⟨rfl,rfl⟩ := Fin.cons_inj.mp h
      rfl
    refine ⟨(T.sigma C).image extend,?_,?_⟩
    · rw [card_image_of_injective _ hi, card_sigma,pow_succ]
      refine (Nat.mul_le_mul_right d hT).trans ?_
      calc
        _ = ∑ _ ∈ T, d := by simp
        _ ≤ _ := sum_le_sum fun v _ => by
          unfold C
          have hh : (univ.image v).card ≤ m := card_image_le.trans (by simp)
          have := h 0
          exact (show d ≤ (Y 0).card - (univ.image v).card by omega).trans (le_card_sdiff _ _)
    · intro v hv
      obtain ⟨⟨w,x⟩,hw,rfl⟩ := mem_image.mp hv
      obtain ⟨ht,hx⟩ := mem_sigma.mp hw
      obtain ⟨hw1,hw2⟩ := hY w ht
      obtain ⟨hx1,hx2⟩ := mem_sdiff.mp hx
      refine ⟨Fin.cons_injective_of_injective ?_ hw1,?_⟩
      · rintro ⟨i,hi⟩
        exact hx2 (mem_image.mpr ⟨i,mem_univ i,hi⟩)
      · intro i
        cases i using Fin.cases with
        | zero => simpa [extend] using hx1
        | succ j => simpa [extend] using hw2 j

/-- Recover an avoiding permutation by ranking the chosen columns. -/
lemma matching_count (ha : ¬ Contains A P) (r : Fin m → Fin n) (hr : StrictMono r)
    (V : Finset (Fin m → Fin n)) (h : ∀ v ∈ V, Function.Injective v ∧ ∀ i, (r i,v i) ∈ A) :
    V.card ≤ n.choose m * (avoid P m).card := by
  let U := (univ : Finset (Fin n)).powersetCard m
  let c (s : U) := s.val.orderEmbOfFin ((mem_powersetCard.mp s.property).2)
  let f (s : U) (Q : Pattern m) := fun i => c s (Q i)
  have hs : V ⊆ U.attach.biUnion (fun s => (avoid P m).image (f s)) := by
    intro v hv
    obtain ⟨hi,hm⟩ := h v hv
    let s : U := ⟨univ.image v,mem_powersetCard.mpr
      ⟨subset_univ _,by rw [card_image_of_injective _ hi]; simp⟩⟩
    have he : ∀ i, ∃ j, c s j = v i := by
      intro i
      have hh : v i ∈ univ.image (c s) := by
        rw [show univ.image (c s) = s.val from image_orderEmbOfFin_univ _ _]
        exact mem_image_of_mem _ (mem_univ _)
      obtain ⟨j,_,hj⟩ := mem_image.mp hh
      exact ⟨j,hj⟩
    choose g hg using he
    have hgi : Function.Injective g := by
      intro i j hij
      apply hi
      rw [← hg,← hg,hij]
    let Q : Pattern m := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hgi,rfl⟩)
    have heq : ∀ i, c s (Q i) = v i := hg
    refine mem_biUnion.mpr ⟨s,mem_attach _ _,mem_image.mpr ⟨Q,?_,funext heq⟩⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rintro ⟨a,b,h1,h2,h3⟩
    apply ha
    refine ⟨r ∘ a,c s ∘ b,hr.comp h1,(c s).strictMono.comp h2,?_⟩
    intro i
    obtain ⟨j,_,hj⟩ := mem_image.mp (h3 i)
    obtain ⟨hji,hq⟩ := Prod.mk.inj hj
    change (r (a i), c s (b (P i))) ∈ A
    rw [← hq,← hji,heq]
    exact hm j
  calc
    _ ≤ _ := (card_le_card hs).trans card_biUnion_le
    _ ≤ ∑ _ ∈ U.attach, (avoid P m).card := sum_le_sum fun _ _ => card_image_le
    _ = _ := by simp [U,card_powersetCard]

def row (A : Board n) (x : Fin n) : Finset (Fin n) := univ.filter fun y => (x,y) ∈ A

lemma large_rows (hc : (3*m)*n ≤ A.card) (hn : 0 < n) :
    ∃ r : Fin m → Fin n, StrictMono r ∧ ∀ i, m+m ≤ (row A (r i)).card := by
  let R := univ.filter fun x => m+m ≤ (row A x).card
  have hs : A.card = ∑ i, (row A i).card := by
    unfold row
    simp_rw [card_filter]
    rw [← Fintype.sum_prod_type (fun z => if z ∈ A then (1:ℕ) else 0)]
    simp
  have hR : m ≤ R.card := by
    by_contra! h
    have h' : A.card ≤ (m+m)*n + R.card*n := by
      rw [hs]
      calc
        _ ≤ ∑ i : Fin n, ((m+m) + if m+m ≤ (row A i).card then n else 0) :=
          sum_le_sum fun i _ => by
            have hi : (row A i).card ≤ n := (card_le_univ _).trans (by simp)
            split <;> omega
        _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [R,mul_comm]
    nlinarith [Nat.mul_lt_mul_of_pos_right h hn]
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hR
  exact ⟨_,(T.orderEmbOfFin ht).strictMono, fun i => (mem_filter.mp (hT (T.orderEmbOfFin_mem ht i))).2⟩

lemma many_avoiders (ha : ¬ Contains A P) (hn : 0 < n)
    (hc : (3*m)*n ≤ A.card) {x : ℕ} (he : n ≤ d * m) (hd : 3*d*x ≤ m) :
    x^m ≤ (avoid P m).card := by
  obtain ⟨r,hr,hY⟩ := large_rows hc hn
  obtain ⟨V,hV,h⟩ := assignments (fun i => row A (r i)) hY
  have hp : 0 < 3*d := by
    have : 0 < d*m := hn.trans_le he
    exact Nat.mul_pos (by decide) (Nat.pos_of_mul_pos_right this)
  apply le_of_mul_le_mul_left _ (pow_pos hp m)
  calc
    _ = (3*d*x)^m := (mul_pow _ _ _).symm
    _ ≤ m^m := Nat.pow_le_pow_left hd m
    _ ≤ V.card := hV
    _ ≤ n.choose m * (avoid P m).card := matching_count ha r hr V fun v hv =>
      ⟨(h v hv).1,fun i => (mem_filter.mp ((h v hv).2 i)).2⟩
    _ ≤ _ := Nat.mul_le_mul_right _ (choose_le he)

lemma avoiders_power {h : ℕ} (hh : 2 ≤ h) {A : Board (2^(6*h))} (ha : ¬ Contains A P)
    (hc : 2^(11*h) ≤ A.card) : ∃ m : ℕ, 0 < m ∧ (2^h)^m ≤ (avoid P m).card := by
  let m := 2^(5*h-2)
  let d := 2^(h+2)
  have hm : 0 < m := by unfold m; positivity
  refine ⟨m,hm,many_avoiders (d := d) ha (by positivity) ?_ ?_ ?_⟩
  · refine le_trans ?_ hc
    unfold m
    calc
      _ ≤ (2^2 * 2^(5*h-2)) * 2^(6*h) := by gcongr; norm_num
      _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega
  · unfold d m
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · unfold d m
    calc
      _ ≤ (2^2 * 2^(h+2)) * 2^h := by gcongr; norm_num
      _ ≤ _ := by rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
end Maximal.Transfer

namespace Maximal
variable {k n : ℕ} {P : Pattern k}

/-- Even the trivial density at order k proves finiteness. -/
lemma finite_bound (hk : 2 ≤ k) (P : Pattern k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n (A : Board n), ¬ Contains A P → (A.card : ℝ) ≤ C * n := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  let η : ℝ := 1 / (4 * (k:ℝ)^2)
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1/4 := by
    unfold η
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith
  have hf : Forces P k η := by
    intro A h
    have he : (1-η)*(k:ℝ)^2 = (k:ℝ)^2-1/4 := by
      unfold η
      field_simp
    have hcard : k^2 ≤ A.card := by
      by_contra! hl
      have hlt : (A.card:ℝ)+1 ≤ (k:ℝ)^2 := by exact_mod_cast Nat.succ_le_of_lt hl
      linarith
    have huniv := A.eq_univ_of_card (le_antisymm (card_le_univ _) (by simpa [sq] using hcard))
    rw [huniv]
    exact ⟨id,id,strictMono_id,strictMono_id,fun i => mem_univ _⟩
  exact ⟨_, Real.one_le_exp (by positivity), transfer hk hη hη' hf⟩

lemma FH_ge_card (hk : 2 ≤ k) {A : Board n} (ha : ¬ Contains A P) :
    A.card / (n:ℝ) ≤ FH P := by
  obtain ⟨C,hC,H⟩ := finite_bound hk P
  apply le_csSup _ (show (A.card / (n:ℝ)) ∈
      {x : ℝ | ∃ (n : ℕ) (A : Board n), ¬ Contains A P ∧ x = A.card / (n : ℝ)} from
       ⟨n,A,ha,rfl⟩)
  refine ⟨C,?_⟩
  rintro _ ⟨m,B,hB,rfl⟩
  rcases m.eq_zero_or_pos with rfl|hm
  · simpa using (show (0:ℝ) ≤ C by linarith)
  exact (div_le_iff₀ (by positivity)).mpr (H _ _ hB)

lemma SW_ge_count (hk : 2 ≤ k) (hn : 0 < n) :
    ((avoid P n).card : ℝ) ^ ((n:ℝ)⁻¹) ≤ SW P := by
  obtain ⟨C,hC,H⟩ := finite_bound hk P
  apply le_csSup _ (show ((avoid P n).card : ℝ) ^ ((n:ℝ)⁻¹) ∈
      {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = ((avoid P n).card : ℝ) ^ ((n : ℝ)⁻¹)} from
      ⟨n,hn,rfl⟩)
  refine ⟨(2:ℝ)^64 * C^2,?_⟩
  rintro _ ⟨m,hm,rfl⟩
  exact avoid_root C hC H m hm

theorem SW_lower (hk : 2 ≤ k) {h : ℕ} (hh : 2 ≤ h) {A : Board (2^(6*h))}
    (ha : ¬ Contains A P) (hc : 2^(11*h) ≤ A.card) : (2:ℝ)^h ≤ SW P := by
  obtain ⟨m,hm,hc'⟩ := Transfer.avoiders_power hh ha hc
  have h' : ((2:ℝ)^h)^m ≤ (avoid P m).card := by exact_mod_cast hc'
  refine le_trans ?_ (SW_ge_count hk hm)
  exact le_trans (Real.pow_rpow_inv_natCast (show 0 ≤ (2:ℝ)^h by positivity) hm.ne').symm.le
    (Real.rpow_le_rpow (by positivity) h' (by positivity))

theorem FH_lower (hk : 2 ≤ k) {h : ℕ} {A : Board (2^(6*h))}
    (ha : ¬ Contains A P) (hc : 2^(11*h) ≤ A.card) : (2:ℝ)^h ≤ FH P := by
  refine le_trans ?_ (FH_ge_card hk ha)
  rw [le_div_iff₀ (by positivity)]
  push_cast
  rw [← pow_add]
  exact (pow_le_pow_right₀ (by norm_num) (show h + 6*h ≤ 11*h by omega)).trans (by exact_mod_cast hc)

end Maximal
