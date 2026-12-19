module

public import Maximal.LowerDensity

@[expose] public section

/-! The full m by m grid. A permutation with one point per cell is determined
by the order of the column intervals in each row interval and the order of
the row intervals in each column interval. -/
noncomputable section
open Finset
open scoped Classical
namespace Maximal.Grid

variable {m : ℕ}

def Full (P : Pattern (m*m)) : Prop :=
  Function.Injective fun i => (i.val / m, (P i).val / m)

def allFull (m : ℕ) := (univ : Finset (Pattern (m*m))).filter Full

abbrev Families (m : ℕ) := (Fin m → Pattern m) × (Fin m → Pattern m)

def pair (i j : Fin m) := finProdFinEquiv (i,j)

def hi (i : Fin (m*m)) : Fin m := (finProdFinEquiv.symm i).1
def lo (i : Fin (m*m)) : Fin m := (finProdFinEquiv.symm i).2

lemma hi_val (i : Fin (m*m)) : (hi i).val = i.val / m := rfl

@[simp] lemma hi_pair (i j : Fin m) : hi (pair i j) = i := by simp [hi,pair]
@[simp] lemma lo_pair (i j : Fin m) : lo (pair i j) = j := by simp [lo,pair]
@[simp] lemma pair_hi_lo (i : Fin (m*m)) : pair (hi i) (lo i) = i := finProdFinEquiv.apply_symm_apply i

def rows (L : Fin m → Pattern m) : Equiv.Perm (Fin m × Fin m) where
  toFun z := (z.1,L z.1 z.2)
  invFun z := (z.1,(L z.1).symm z.2)
  left_inv z := by simp
  right_inv z := by simp

def build (z : Families m) : Pattern (m*m) :=
  (((finProdFinEquiv.symm.trans (rows z.1)).trans (Equiv.prodComm _ _)).trans
    (rows z.2)).trans finProdFinEquiv

lemma build_apply (z : Families m) (x : Fin (m*m)) :
    build z x = pair (z.1 (hi x) (lo x)) (z.2 (z.1 (hi x) (lo x)) (hi x)) := rfl

@[simp] lemma build_pair (z : Families m) (i j : Fin m) :
    build z (pair i j) = pair (z.1 i j) (z.2 (z.1 i j) i) := by
  rw [build_apply, hi_pair, lo_pair]

lemma build_full (z : Families m) : Full (build z) := by
  intro x y h
  have h1 : hi x = hi y := Fin.ext (Prod.mk.inj h).1
  have h2 : hi (build z x) = hi (build z y) := Fin.ext (Prod.mk.inj h).2
  rw [build_apply,build_apply,hi_pair,hi_pair,h1] at h2
  have hl := (z.1 (hi y)).injective h2
  exact (pair_hi_lo x).symm.trans (by rw [h1,hl,pair_hi_lo])

lemma build_inj : Function.Injective (build (m:=m)) := by
  rintro ⟨L,R⟩ ⟨L',R'⟩ h
  have he (i j : Fin m) := DFunLike.congr_fun h (pair i j)
  simp only [build_pair] at he
  have hl : L = L' := by
    funext i
    apply Equiv.ext
    intro j
    simpa using congrArg hi (he i j)
  subst L'
  suffices hR : R = R' by rw [hR]
  funext j
  apply Equiv.ext
  intro i
  simpa using congrArg lo (he i ((L i).symm j))

lemma build_surj {P : Pattern (m*m)} (hp : Full P) : ∃ z : Families m, build z = P := by
  let f (i j : Fin m) := hi (P (pair i j))
  have hf (i : Fin m) : Function.Injective (f i) := by
    intro j j' h
    have he : pair i j = pair i j' := by
      apply hp
      exact Prod.ext (congrArg Fin.val ((hi_pair i j).trans (hi_pair i j').symm))
        (congrArg Fin.val h)
    simpa using congrArg lo he
  let L (i : Fin m) : Pattern m :=
    Equiv.ofBijective (f i) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf i,rfl⟩)
  have hL (i j : Fin m) : hi (P (pair i j)) = L i j := rfl
  let g (j i : Fin m) := lo (P (pair i ((L i).symm j)))
  have hg (j : Fin m) : Function.Injective (g j) := by
    intro i i' h
    have he : P (pair i ((L i).symm j)) = P (pair i' ((L i').symm j)) := by
      apply finProdFinEquiv.symm.injective
      refine Prod.ext ?_ h
      change hi _ = hi _
      rw [hL,hL,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    simpa using congrArg hi (P.injective he)
  let R (j : Fin m) : Pattern m :=
    Equiv.ofBijective (g j) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hg j,rfl⟩)
  have hR (i j : Fin m) : R (L i j) i = lo (P (pair i j)) := by
    change lo (P (pair i ((L i).symm (L i j)))) = _
    rw [Equiv.symm_apply_apply]
  refine ⟨(L,R),Equiv.ext fun x => ?_⟩
  rw [build_apply]
  change pair (L (hi x) (lo x)) (R (L (hi x) (lo x)) (hi x)) = _
  rw [hR,← hL,pair_hi_lo,pair_hi_lo]

def fullEquiv (m : ℕ) : Families m ≃ {P : Pattern (m*m) // Full P} :=
  Equiv.ofBijective (fun z => ⟨build z,build_full z⟩)
    ⟨fun _ _ h => build_inj (congrArg Subtype.val h),fun P => by
      obtain ⟨z,hz⟩ := build_surj P.property
      exact ⟨z,Subtype.ext hz⟩⟩

theorem full_count (m : ℕ) : (allFull m).card = m.factorial ^ (2*m) := by
  have hs : allFull m = univ.image (build (m:=m)) := by
    ext P
    simp only [allFull,mem_filter,mem_univ,true_and,mem_image]
    exact ⟨build_surj, by rintro ⟨z,rfl⟩; exact build_full z⟩
  rw [hs,card_image_of_injective _ build_inj,card_univ]
  simp [Families,Pattern,Fintype.card_perm,two_mul,pow_add]

def grid (m : ℕ) := build (m:=m) (fun _ => Equiv.refl _,fun _ => Equiv.refl _)

theorem grid_full (m : ℕ) : Full (grid m) := build_full _

theorem grid_apply (i j : Fin m) : grid m (pair i j) = pair j i := by simp [grid]

/-- The two halves of the binary expansion are exchanged, and the digits
in each half are reversed. The least significant digit has index zero. -/
def flipDigits (a : ℕ) : Equiv.Perm (Fin a → Fin 2) where
  toFun f i := f i.rev
  invFun f i := f i.rev
  left_inv f := by ext; simp
  right_inv f := by ext; simp

def flipHalf (a : ℕ) : Pattern (2^a) :=
  (finFunctionFinEquiv.symm.trans (flipDigits a)).trans finFunctionFinEquiv

def bitReverse (a : ℕ) : Pattern ((2^a)*(2^a)) := build (fun _ => flipHalf a,fun _ => flipHalf a)

theorem reverse_full (a : ℕ) : Full (bitReverse a) := build_full _

theorem reverse_apply {a : ℕ} (u v : Fin a → Fin 2) :
    bitReverse a (pair (finFunctionFinEquiv u) (finFunctionFinEquiv v)) =
    pair (finFunctionFinEquiv fun i => v i.rev) (finFunctionFinEquiv fun i => u i.rev) := by
  simp only [bitReverse, build_pair, flipHalf, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

def cell {n : ℕ} (P : Pattern n) (s i j : ℕ) :=
  univ.filter (fun x => x.val / s = i ∧ (P x).val / s = j)

lemma cell_eq {P : Pattern (m*m)} (h : Full P) (i j : Fin m) :
    (cell P m i.val j.val).card = 1 := by
  obtain ⟨⟨L,R⟩,rfl⟩ := build_surj h
  let x := pair i ((L i).symm j)
  have hx : x ∈ cell (build (L,R)) m i.val j.val := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [← hi_val,← hi_val]
    simp [x]
  refine card_eq_one.mpr ⟨x,eq_singleton_iff_unique_mem.mpr ⟨hx,?_⟩⟩
  intro y hy
  apply h
  exact Prod.ext ((mem_filter.mp hy).2.1.trans (mem_filter.mp hx).2.1.symm)
    ((mem_filter.mp hy).2.2.trans (mem_filter.mp hx).2.2.symm)

open Lower in
theorem full_density (hm : 0 < m) {P : Pattern (m*m)} (h : Full P) :
    2 * density P = m := by
  let f := fun i : Fin (m*m) => i.val / m
  have hf : Monotone f := fun _ _ h => Nat.div_le_div_right h
  have hcell : (cells P f f).card = m*m := by
    unfold cells
    rw [card_image_of_injective _ h]
    simp
  have hrow : univ.image f = range m := by
    ext i
    constructor
    · intro hi'
      obtain ⟨x,_,rfl⟩ := mem_image.mp hi'
      exact mem_range.mpr (hi x).isLt
    · intro hi'
      let x : Fin m := ⟨i,mem_range.mp hi'⟩
      exact mem_image.mpr ⟨pair x x,mem_univ _,congrArg Fin.val (hi_pair x x)⟩
  have hr : ratio P f f = (m:ℝ)/2 := by
    rw [ratio,hcell,hrow,card_range,Nat.cast_mul]
    have hm' : 0 < (m:ℝ) := by positivity
    field_simp
    ring
  have h₁ := ratio_le_density (P := P) hf hf
  have h₂ := density_le_sqrt P
  rw [Nat.cast_mul,Real.sqrt_mul_self (Nat.cast_nonneg _)] at h₂
  linarith
end Maximal.Grid
