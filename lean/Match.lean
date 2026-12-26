import Std

namespace Room

-- Slots 0, 1, 2 in cyclic order.
inductive I where | z | p | x deriving DecidableEq, Repr
open I
def next : I → I | z => p | p => x | x => z
def prev : I → I | z => x | p => z | x => p
@[simp] theorem np (a : I) : next (prev a) = a := by cases a <;> rfl
@[simp] theorem pn (a : I) : prev (next a) = a := by cases a <;> rfl
@[simp] theorem nn (a : I) : next (next a) = prev a := by cases a <;> rfl
@[simp] theorem pp (a : I) : prev (prev a) = next a := by cases a <;> rfl
@[simp] theorem na (a : I) : next a ≠ a := by cases a <;> decide
@[simp] theorem pa (a : I) : prev a ≠ a := by cases a <;> decide
@[simp] theorem npa (a : I) : next a ≠ prev a := by cases a <;> decide
theorem cycle (a b : I) : b = a ∨ b = next a ∨ b = prev a := by cases a <;> cases b <;> decide

-- S z, S p and S x are P, Q and R.
inductive T (m v : Nat) where
  | D (i : Fin m) | V (j : Fin v) | S (j : I)
  | C (i : Fin m) | F (j : I)
  deriving DecidableEq
abbrev Person (m v : Nat) := T m v × I
abbrev Region (α : Type) := α → Prop
abbrev Gains (α : Type) := α → α → Prop

variable {α β : Type}
structure Matching (α : Type) where
  mate : α → α
  back : ∀ i, mate (mate i) = i

instance : CoeFun (Matching α) (fun _ => α → α) := ⟨Matching.mate⟩

theorem Matching.inj (M : Matching α) {a b : α} (e : M a = M b) : a = b := by
  rw [← M.back a, e, M.back]

-- A score threshold is witnessed by distinct strict improvers.
def AtLeast (g : Gains α) (N : Matching α) (n : Nat) :=
  ∃ l : List α, l.Nodup ∧ n ≤ l.length ∧ ∀ a ∈ l, g a (N a)

def Can (g : Gains α) (A : Region α) (n : Nat) :=
  ∃ (N : Matching α) (l : List α), l.Nodup ∧ n ≤ l.length ∧
    ∀ a ∈ l, A a ∧ A (N a) ∧ g a (N a)

def union (A B : Region α) := fun a => A a ∨ B a
def apart (A B : Region α) := ∀ a, A a → B a → False
def pair (a b : α) : Region α := fun c => c = a ∨ c = b

variable {g : Gains α} {A B D : Region α} {n k : Nat}

theorem Can.realize (c : Can g A n) : ∃ N, AtLeast g N n := by
  obtain ⟨N,l,h,b,d⟩ := c
  exact ⟨N,l,h,b,fun i a => (d i a).2.2⟩

theorem Can.weaken (c : Can g A n) (h : k ≤ n) : Can g A k := by
  obtain ⟨N,l,a,b,d⟩ := c
  exact ⟨N,l,a,by omega,d⟩

theorem Can.grow (c : Can g A n) (h : ∀ a, A a → B a) : Can g B n := by
  obtain ⟨N,l,a,b,d⟩ := c
  refine ⟨N,l,a,b,?_⟩
  intro x hx
  obtain ⟨i,j,k⟩ := d x hx
  exact ⟨h _ i,h _ j,k⟩

theorem Can.zero (g : Gains α) (A : Region α) : Can g A 0 :=
  ⟨⟨id,fun _ => rfl⟩,[],by simp⟩

theorem Can.add (a : Can g A n) (b : Can g B k) (h : apart A B) :
    Can g (union A B) (n+k) := by
  classical
  obtain ⟨M,l,nl,hl,al⟩ := a
  obtain ⟨N,r,nr,hr,ar⟩ := b
  let f := fun i => if A i then (if A (M i) then M i else i)
                    else (if A (N i) then i else N i)
  have hf : ∀ i, f (f i) = i := by
    intro i
    by_cases u : A i
    · by_cases v : A (M i) <;> simp [f,u,v,M.back]
    · by_cases v : A (N i) <;> simp [f,u,v,N.back]
  refine ⟨⟨f,hf⟩, l ++ r, List.pairwise_append.mpr ⟨nl,nr,?_⟩, by simp; omega, ?_⟩
  · intro x hx y hy e
    subst y
    exact h x (al _ hx).1 (ar _ hy).1
  intro x hx
  change union A B x ∧ union A B (f x) ∧ g x (f x)
  rcases List.mem_append.mp hx with u|v
  · obtain ⟨i,j,w⟩ := al _ u
    rw [show f x = M x by simp [f,i,j]]
    exact ⟨.inl i,.inl j,w⟩
  · obtain ⟨i,j,w⟩ := ar _ v
    have s : ¬A x := fun e => h _ e i
    have t : ¬A (N x) := fun e => h _ e j
    rw [show f x = N x by simp [f,s,t]]
    exact ⟨.inr i,.inr j,w⟩

def swap [DecidableEq α] (a b : α) : Matching α :=
  ⟨fun x => if x = a then b else if x = b then a else x, by
    intro i
    by_cases e : a = b
    · subst b; by_cases h : i = a <;> simp [h]
    by_cases h : i = a <;> by_cases j : i = b <;> simp_all⟩

theorem one [DecidableEq α] {a b : α} (h : g a b) : Can g (pair a b) 1 := by
  refine ⟨swap a b,[a],by simp,by simp,?_⟩
  simp [swap, pair,h]

theorem two [DecidableEq α] {a b : α} (ne : a ≠ b) (h : g a b) (j : g b a) :
    Can g (pair a b) 2 := by
  refine ⟨swap a b,[a,b],by simp [ne],by simp,?_⟩
  simp [swap, pair, ne.symm,h,j]

theorem many (l : List β) (s : β → Region α) (h : l.Nodup)
    (dj : ∀ i j, i ≠ j → apart (s i) (s j)) (a : ∀ i ∈ l, Can g (s i) k) :
    Can g (fun x => ∃ i ∈ l, s i x) (l.length*k) := by
  induction l with
  | nil => rw [List.length_nil, Nat.zero_mul]; exact Can.zero _ _
  | cons i l ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp h
    have b := ih d (fun j hj => a _ (by simp [hj]))
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    refine ((a i (by simp)).add b ?_).grow ?_
    · rintro x hx ⟨j,hj,t⟩
      exact dj i j (by intro e; exact n (e.symm ▸ hj)) x hx t
    · rintro x (hx|⟨j,hj,t⟩)
      · exact ⟨i,by simp,hx⟩
      · exact ⟨j,by simp [hj],t⟩

theorem map_distinct {l : List α} (nd : l.Nodup) (f : α → β)
    (h : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro e
      obtain ⟨j,hj,he⟩ := List.mem_map.mp e
      exact n ((h j (by simp [hj]) i (by simp) he) ▸ hj)
    · exact ih d (fun a x b y => h a (by simp [x]) b (by simp [y]))

theorem size (l r : List α) (nd : l.Nodup) (sub : l ⊆ r) : l.length ≤ r.length := by
  classical
  induction l generalizing r with
  | nil => simp
  | cons i l ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    have hi := sub (by simp : i ∈ i :: l)
    have s : l ⊆ r.erase i := by
      intro j hj
      exact (List.mem_erase_of_ne (by intro e; exact n (e ▸ hj) : j ≠ i)).mpr
        (sub (List.mem_cons_of_mem _ hj))
    have h := ih _ d s
    rw [List.length_erase_of_mem hi] at h
    have : 0 < r.length := List.length_pos_of_mem hi
    simp; omega

theorem fin_nd (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ,List.nodup_cons]
    exact ⟨by simp; intro x _ h; have := congrArg Fin.val h; simp at this, map_distinct ih _ (by simp)⟩

@[simp] theorem fin_mem {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  have h : i.val < (List.finRange n).length := by simp
  simpa using List.getElem_mem h

end Room
