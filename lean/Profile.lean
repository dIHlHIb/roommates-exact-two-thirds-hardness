import Match
namespace Room
open I T

abbrev Formula (m v : Nat) := Fin m → I → Fin v × Bool
abbrev Assignment (v : Nat) := Fin v → Bool
variable {m v : Nat}
def satisfied (f : Formula m v) (a : Assignment v) :=
  ∀ c, ∃ i, a (f c i).1 = (f c i).2
def Sat (f : Formula m v) := ∃ a, satisfied f a

def idx : I → Nat | z => 0 | p => 1 | x => 2
theorem small (i : I) : idx i ≤ 2 := by cases i <;> decide
theorem unique (i j : I) : idx i = idx j → i = j := by cases i <;> cases j <;> decide

-- Triangle order breaks ties in the unmentioned tails and orders the D block.
def number : T m v → Nat
  | D c => c.val
  | C c => m + c.val
  | V i => 2*m + i.val
  | S i => 2*m + v + idx i
  | F i => 2*m + v + 3 + idx i

theorem number_inj {a b : T m v} (h : number a = number b) : a = b := by
  cases a <;> cases b <;> simp only [number] at h <;>
    first | (congr 1; apply unique; omega) | (congr 1; omega) |
      (rename_i i j; first | (have := small i; have := small j; omega) |
        (have := small i; omega) | (have := small j; omega) | omega)

def code (a : Person m v) := 3 * number a.1 + idx a.2
theorem code_inj {a b : Person m v} (e : code a = code b) : a = b := by
  have u := small a.2
  have w := small b.2
  unfold code at e
  exact Prod.ext (number_inj (by omega)) (unique _ _ (by omega))

-- Within L, positive uses positions 1 then 0. Negative uses only 2.
def lit (sign : Bool) (j : I) : Prop := (j = x ↔ sign = false)
def literalKey (sign : Bool) (j : I) : Nat :=
  match sign,j with
  | true,p | false,x => 1
  | true,z => 2
  | _,_ => 12

def clauseKey (c : Fin m) (l : Fin v × Bool) (i : I) (y : Person m v) : Nat :=
  if y.1 = D c then (if i = x then 4 else 1) + idx y.2
  else if y.1 = V l.1 then
    let k := literalKey l.2 y.2
    if k = 12 then 12 else if i = x then k else 3+k
  else 12

def fanKey (j i : I) (y : Person m v) : Nat :=
  if i = z ∧ y = (F (next j),z) then 1
  else if i = z ∧ y = (F (prev j),z) then 2
  else if y.1 = S z then 3 + idx y.2
  else if y.1 = S p then 6 + idx y.2
  else if (match y.1 with | D _ => true | _ => false) then 9
  else if y = (S x,z) then 10
  else 12

def supply : T m v → Bool
  | F _ | C _ => false
  | _ => true

def outside (f : Formula m v) (i : I) (y : Person m v) : T m v → Nat
  | F j => fanKey j i y
  | C c => clauseKey c (f c i) i y
  | V _ => if y.1 = S x then 2 + idx y.2 else 12
  | _ => 12

-- Rank 13 denotes staying single. Smaller keys are preferred.
def key (f : Formula m v) (t : T m v) (i : I) (y : Person m v) : Nat :=
  if y.1 = t then
    if y.2 = next i then 0 else if y.2 = i then 13 else if supply t then 1 else 11
  else outside f i y t

def Better (f : Formula m v) (u a b : Person m v) :=
  key f u.1 u.2 a < key f u.1 u.2 b ∨
  (key f u.1 u.2 a = key f u.1 u.2 b ∧ code a < code b)

def gain (f : Formula m v) (M : Matching (Person m v)) : Gains (Person m v) :=
  fun a b => Better f a b (M a)

variable {f : Formula m v} {M : Matching (Person m v)} {t : T m v} {i : I} {a b : Person m v}

theorem strict (f : Formula m v) (u a b c : Person m v) :
    ¬ Better f u a a ∧ (a ≠ b → Better f u a b ∨ Better f u b a) ∧
    (Better f u a b → Better f u b c → Better f u a c) := by
  unfold Better
  refine ⟨by omega, ?_, by omega⟩
  intro h
  have : code a ≠ code b := fun e => h (code_inj e)
  omega

theorem keyBounds (f : Formula m v) (t : T m v) (i : I) (y : Person m v) :
    0 < outside f i y t ∧ outside f i y t ≤ 12 ∧
    (supply t = true → 1 < outside f i y t) := by
  have h := small y.2
  cases t with
  | C c =>
    simp [outside, clauseKey, supply]
    have a : 0 < literalKey (f c i).2 y.2 ∧ literalKey (f c i).2 y.2 ≤ 2 ∨
        literalKey (f c i).2 y.2 = 12 := by
      cases (f c i).2 <;> cases y.2 <;> decide
    split <;> try omega
    all_goals split <;> try omega
    all_goals split <;> try omega
    all_goals split <;> try omega
  | F j =>
    simp [outside, fanKey, supply]
    split <;> try omega
    all_goals split <;> try omega
    all_goals split <;> try omega
    all_goals split <;> try omega
    all_goals split <;> try omega
    all_goals split <;> try omega
    all_goals split <;> omega
  | V j => simp only [outside, supply]; split <;> omega
  | _ => simp [outside, supply]

@[simp] theorem self_key (f : Formula m v) (t : T m v) (i : I) : key f t i (t,i) = 13 := by
  simp [key, Ne.symm (na i)]
@[simp] theorem top_key (f : Formula m v) (t : T m v) (i : I) : key f t i (t,next i) = 0 := by
  simp [key]
@[simp] theorem pred_key (f : Formula m v) (t : T m v) (i : I) :
    key f t i (t,prev i) = if supply t then 1 else 11 := by
  simp [key, Ne.symm (npa i)]

theorem complete (f : Formula m v) (a b : Person m v) (h : b ≠ a) : Better f a b a := by
  left
  obtain ⟨t,i⟩ := a
  change key f t i b < key f t i (t,i)
  rw [self_key]
  have k := keyBounds f t i b
  unfold key
  split
  · rename_i e
    have : b.2 ≠ i := fun a => h (Prod.ext e a)
    split <;> simp [this] <;> split <;> decide
  · omega

theorem first (f : Formula m v) (h : a ≠ (t,next i)) :
    Better f (t,i) (t,next i) a := by
  left
  change key f t i (t,next i) < key f t i a
  rw [top_key]
  unfold key
  split
  · rename_i e
    have : a.2 ≠ next i := fun b => h (Prod.ext e b)
    simp only [this, ↓reduceIte]; split <;> try decide
    split <;> decide
  · exact (keyBounds _ _ _ _).1

theorem noFirst (e : M (t,i) = (t,next i)) (y : Person m v) : ¬ gain f M (t,i) y := by
  intro h
  have j : Better f (t,i) y (t,next i) := e ▸ (show Better f (t,i) y (M (t,i)) from h)
  by_cases a : y = (t,next i)
  · subst y; exact (strict f (t,i) (t,next i) (t,i) (t,i)).1 j
  · exact (strict f (t,i) (t,next i) y y).1 ((strict f _ _ _ _).2.2 (first f a) j)

theorem improve (h : key f t i a < key f t i (M (t,i))) : gain f M (t,i) a := .inl h

theorem necessary (h : gain f M (t,i) a) :
    key f t i a ≤ key f t i (M (t,i)) ∧ a ≠ M (t,i) := by
  change Better _ _ _ _ at h
  unfold Better at h
  simp only at h
  exact ⟨by omega, by intro e; rw [e] at h; omega⟩

end Room
