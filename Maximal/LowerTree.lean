module

public import Maximal.LowerProduct

@[expose] public section

noncomputable section
open Finset
namespace Maximal.Lower
open scoped Classical

/-! Visit the root, the left subtree and then the right subtree.
At a visited node we record its mark and the presence of its two children. -/

abbrev Node := ℕ × ℕ

def up (x : Node) : Node := (x.1+1, x.2 / 2)

def Closed (h : ℕ) (T : Finset Node) :=
  ∀ x ∈ T, x = (h,0) ∨ (x.1 < h ∧ up x ∈ T)

/-- The subtree of the dyadic interval of length 2^i in position j. -/
def visit (T : Finset Node) : ℕ → ℕ → List Node
  | 0, j => if (0,j) ∈ T then [(0,j)] else []
  | i+1, j => if (i+1,j) ∈ T then
      (i+1,j) :: (visit T i (2*j) ++ visit T i (2*j+1)) else []

variable {S T M N : Finset Node} {i j : ℕ} {x : Node}

lemma visit_bounds (hx : x ∈ visit T i j) :
    x ∈ T ∧ x.1 ≤ i ∧ x.2 / 2^(i-x.1) = j := by
  induction i generalizing j with
  | zero =>
    by_cases ht : (0,j) ∈ T
    · simp [visit,ht] at hx
      subst x
      simp [ht]
    · simp [visit,ht] at hx
  | succ i ih =>
    by_cases ht : (i+1,j) ∈ T
    · rw [visit,ite_eq_left ht,List.mem_cons,List.mem_append] at hx
      rcases hx with rfl|h|h
      · simp [ht]
      · obtain ⟨h₁,h₂,h₃⟩ := ih h
        refine ⟨h₁,by omega,?_⟩
        rw [show i+1-x.1 = i-x.1+1 by omega,pow_succ,← Nat.div_div_eq_div_mul,h₃]
        omega
      · obtain ⟨h₁,h₂,h₃⟩ := ih h
        refine ⟨h₁,by omega,?_⟩
        rw [show i+1-x.1 = i-x.1+1 by omega,pow_succ,← Nat.div_div_eq_div_mul,h₃]
        omega
    · simp [visit,ht] at hx

lemma visit_nodup (T : Finset Node) (i j : ℕ) : (visit T i j).Nodup := by
  induction i generalizing j with
  | zero => simp only [visit]; split <;> simp
  | succ i ih =>
    by_cases ht : (i+1,j) ∈ T
    · rw [visit,ite_eq_left ht,List.nodup_cons,List.nodup_append]
      refine ⟨?_,ih _,ih _,?_⟩
      · intro h
        rcases List.mem_append.mp h with h|h <;>
          exact (Nat.not_succ_le_self i) (visit_bounds h).2.1
      · rintro a ha b hb rfl
        have := (visit_bounds ha).2.2.symm.trans (visit_bounds hb).2.2
        omega
    · simp [visit,ht]

lemma visit_start (ht : (i,j) ∈ T) : (i,j) ∈ visit T i j := by
  cases i <;> simp [visit,ht]

lemma visit_child (hx : x ∈ T) (hu : up x ∈ visit T i j) : x ∈ visit T i j := by
  induction i generalizing j with
  | zero =>
    have h := (visit_bounds hu).2.1
    simp [up] at h
  | succ i ih =>
    by_cases ht : (i+1,j) ∈ T
    · rw [visit,ite_eq_left ht,List.mem_cons,List.mem_append] at hu ⊢
      right
      rcases hu with h|h|h
      · obtain ⟨a,b⟩ := x
        simp [up] at h
        rcases h with ⟨rfl,rfl⟩
        rcases (show b = 2*(b/2) ∨ b = 2*(b/2)+1 by omega) with e|e
        · left
          rw [← e]
          exact visit_start hx
        · right
          rw [← e]
          exact visit_start hx
      · exact Or.inl (ih h)
      · exact Or.inr (ih h)
    · simp [visit,ht] at hu

lemma Closed.visited {h : ℕ} (ht : Closed h T) (hx : x ∈ T) : x ∈ visit T h 0 := by
  suffices ∀ i : ℕ, ∀ y ∈ T, h < y.1+i → y ∈ visit T h 0 by
    exact this (h+1) x hx (by omega)
  intro i
  induction i with
  | zero =>
    intro y hy he
    rcases ht y hy with rfl|⟨l,_⟩ <;> simp at he
    omega
  | succ i ih =>
    intro y hy he
    rcases ht y hy with rfl|⟨_,hu⟩
    · exact visit_start hy
    · exact visit_child hy (ih _ hu (by simp only [up]; omega))

abbrev Triple := Bool × Bool × Bool

def recordBits (T M : Finset Node) (x : Node) : Triple :=
  (decide (x ∈ M), decide (0 < x.1 ∧ (x.1-1,2*x.2) ∈ T),
    decide (0 < x.1 ∧ (x.1-1,2*x.2+1) ∈ T))

def encode (T M : Finset Node) (i j : ℕ) := (visit T i j).map (recordBits T M)

lemma Closed.length_encode {h : ℕ} (ht : Closed h T) (M : Finset Node) :
    (encode T M h 0).length = T.card := by
  have e : (visit T h 0).toFinset = T := by
    ext x
    rw [List.mem_toFinset]
    exact ⟨fun hx => (visit_bounds hx).1,ht.visited⟩
  rw [encode,List.length_map,← List.toFinset_card_of_nodup (visit_nodup T h 0),e]

/-- Reading an encoded subtree recovers the marks and the entire unread suffix.
The child bits tell us which of the two recursive calls have input to read. -/
lemma read_subtree {a b : List Triple} (e : (i,j) ∈ S ↔ (i,j) ∈ T)
    (he : encode S M i j ++ a = encode T N i j ++ b) :
    a = b ∧ ∀ x ∈ visit S i j, x ∈ M ↔ x ∈ N := by
  induction i generalizing j a b with
  | zero =>
    by_cases hs : (0,j) ∈ S
    · have ht := e.mp hs
      simp [encode,visit,hs,ht,recordBits] at he
      simpa [visit,hs] using And.intro he.2 he.1
    · simp [encode,visit,hs,mt e.mpr hs] at he
      simp [visit,hs,he]
  | succ i ih =>
    by_cases hs : (i+1,j) ∈ S
    · have ht := e.mp hs
      simp only [encode,visit,ite_eq_left hs,ite_eq_left ht,List.map_cons,List.map_append,
        List.cons_append,List.append_assoc,List.cons.injEq] at he
      have hb : ((i+1,j) ∈ M ↔ (i+1,j) ∈ N) ∧
          ((i,2*j) ∈ S ↔ (i,2*j) ∈ T) ∧ ((i,2*j+1) ∈ S ↔ (i,2*j+1) ∈ T) := by
        simpa [recordBits] using he.1
      obtain ⟨hr,hl⟩ := ih hb.2.1 he.2
      obtain ⟨hab,hr'⟩ := ih hb.2.2 hr
      refine ⟨hab,?_⟩
      intro x hx
      rw [visit,ite_eq_left hs,List.mem_cons,List.mem_append] at hx
      rcases hx with rfl|h|h
      · exact hb.1
      · exact hl _ h
      · exact hr' _ h
    · simp [encode,visit,hs,mt e.mpr hs] at he
      simp [visit,hs,he]

def spine (h : ℕ) (x : Node) :=
  (Icc x.1 h).image fun i => (i, x.2 / 2^(i-x.1))

def path (h a : ℕ) := spine h (0,a)

lemma mem_spine {h : ℕ} {x y : Node} :
    y ∈ spine h x ↔ x.1 ≤ y.1 ∧ y.1 ≤ h ∧ y.2 = x.2 / 2^(y.1-x.1) := by
  rcases y with ⟨i,j⟩
  simp [spine, and_assoc,eq_comm]

lemma self_mem_spine {h : ℕ} {x : Node} (e : x.1 ≤ h) : x ∈ spine h x := by
  simp [mem_spine,e]

lemma mem_path {h a : ℕ} {x : Node} :
    x ∈ path h a ↔ x.1 ≤ h ∧ x.2 = a/2^x.1 := by
  simp [path, mem_spine]

lemma spine_sub {h a : ℕ} {x : Node} (e : x ∈ path h a) : spine h x ⊆ path h a := by
  intro y hy
  obtain ⟨le,le',he⟩ := mem_spine.mp hy
  rw [mem_path]
  exact ⟨le',by rw [he,(mem_path.mp e).2, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le le]⟩

lemma spine_closed {h a : ℕ} {x : Node} (ha : a < 2^h) (e : x ∈ path h a) :
    Closed h (spine h x) := by
  intro y hy
  obtain ⟨le,le',he⟩ := mem_spine.mp hy
  rcases le'.eq_or_lt with heq | hlt
  · left
    apply Prod.ext heq
    have := (mem_path.mp (spine_sub e hy)).2
    simpa [heq,Nat.div_eq_of_lt ha] using this
  · right
    refine ⟨hlt, mem_spine.mpr ?_⟩
    simp only [up]
    refine ⟨by omega, by omega, ?_⟩
    rw [he,Nat.div_div_eq_div_mul,show y.1 + 1 - x.1 = y.1 - x.1 + 1 by omega,pow_succ]

end Maximal.Lower
