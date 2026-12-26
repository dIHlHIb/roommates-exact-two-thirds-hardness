import Profile
namespace Room
open I T
variable {m v : Nat}

def count (m v : Nat) := 2*m + v + 6

def triangles (m v : Nat) : List (T m v) :=
  (List.finRange m).map D ++ (List.finRange m).map C ++ (List.finRange v).map V ++
  [S z, S p, S x, F z, F p, F x]

theorem card : (triangles m v).length = count m v := by
  simp [triangles, count]; omega

theorem listed (t : T m v) : t ∈ triangles m v := by
  cases t with
  | S i | F i => cases i <;> simp [triangles]
  | _ => simp [triangles]

-- Slot a(t) has its first choice. The other endpoint has the
-- predecessor, and the third slot is available for the outside matching.
def other : T m v → T m v
  | C i => D i
  | D i => C i
  | F i => S i
  | S i => F i
  | V i => V i
@[simp] theorem other_other (t : T m v) : other (other t) = t := by cases t <;> rfl

def assignmentSlot (a : Assignment v) (b : Fin m → I) : T m v → I
  | C i => prev (b i)
  | V j => if a j then x else z
  | F _ => z
  | _ => p

def play (a : T m v → I) (u : Person m v) : Person m v :=
  if u.2 = a u.1 then (u.1,next (a u.1)) else
  if u.2 = next (a u.1) then (u.1,a u.1) else (other u.1,prev (a (other u.1)))

@[simp] theorem play_a (a : T m v → I) (t : T m v) :
    play a (t,a t) = (t,next (a t)) := by simp [play]
@[simp] theorem play_b (a : T m v → I) (t : T m v) :
    play a (t,next (a t)) = (t,a t) := by simp [play]
@[simp] theorem play_c (a : T m v → I) (t : T m v) :
    play a (t,prev (a t)) = (other t,prev (a (other t))) := by
  simp [play,Ne.symm (npa (a t))]

def start (a : T m v → I) : Matching (Person m v) :=
  ⟨play a, by
    rintro ⟨t,i⟩
    rcases cycle (a t) i with rfl|rfl|rfl <;> simp⟩

def possible (a : T m v → I) :=
  (triangles m v).map (fun t => (t,next (a t))) ++
  (triangles m v).map (fun t => (t,prev (a t)))

theorem possibleLength (a : T m v → I) : (possible a).length = 2*count m v := by
  simp [possible, card]; omega

theorem restricted {a : T m v → I} {f : Formula m v} {N : Matching (Person m v)}
    {y : Person m v} (h : gain f (start a) y (N y)) : y ∈ possible a := by
  obtain ⟨t,i⟩ := y
  rcases cycle (a t) i with rfl|rfl|rfl
  · exact False.elim (noFirst (M := start a) (play_a a t) _ h)
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,listed t,rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,listed t,rfl⟩)

def Resists (f : Formula m v) (M : Matching (Person m v)) (k : Nat) :=
  ∀ N, ¬ AtLeast (gain f M) N k

theorem cap (f : Formula m v) (a : T m v → I) :
    Resists f (start a) (2*count m v+1) := by
  rintro N ⟨l,nd,hb,h⟩
  have b := size l (possible a) nd (fun i hi => restricted (h i hi))
  rw [possibleLength] at b
  omega

def Full (f : Formula m v) (a : T m v → I) (N : Matching (Person m v)) :=
  ∀ t i, i ≠ a t → gain f (start a) (t,i) (N (t,i))

theorem saturation {f : Formula m v} {a : T m v → I} {N : Matching (Person m v)}
    (h : AtLeast (gain f (start a)) N (2*count m v)) : Full f a N := by
  obtain ⟨l,nd,hb,h⟩ := h
  intro t i ne
  have hp : (t,i) ∈ possible a := by
    rcases cycle (a t) i with e|rfl|rfl
    · contradiction
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,listed t,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,listed t,rfl⟩)
  by_cases hm : (t,i) ∈ l
  · exact h _ hm
  have b := size ((t,i)::l) (possible a) (List.nodup_cons.mpr ⟨hm,nd⟩) (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact hp
    · exact restricted (h _ hy))
  rw [List.length_cons,possibleLength] at b
  omega

theorem demandOptions {f : Formula m v} {a : T m v → I} {N : Matching (Person m v)}
    (h : Full f a N) (t : T m v) :
    N (t,next (a t)) = (t,prev (a t)) ∨
    ((N (t,next (a t))).1 ≠ t ∧ outside f (next (a t)) (N (t,next (a t))) t ≤
      if supply t then 1 else 11) := by
  obtain ⟨u,w⟩ := necessary (h t _ (na _))
  change key _ _ _ _ ≤ key f t (next (a t)) (play a (t,next (a t))) at u
  change _ ≠ play a (t,next (a t)) at w
  rw [play_b] at u w
  have e := pred_key f t (next (a t))
  rw [pn] at e
  rw [e] at u
  by_cases m : (N (t,next (a t))).1 = t
  · left
    rw [key, if_pos m] at u
    rcases cycle (a t) (N (t,next (a t))).2 with j|j|j
    · exact False.elim (w (Prod.ext m j))
    · rw [j, if_neg (Ne.symm (na _)), if_pos rfl] at u
      split at u <;> omega
    · exact Prod.ext m j
  · rw [key, if_neg m] at u
    exact .inr ⟨m,u⟩

theorem release {f : Formula m v} {a : T m v → I} {N : Matching (Person m v)}
    (h : Full f a N) {t : T m v} (s : supply t = true)
    {y : Person m v} (hy : (N y).1 = t) (ne : y.1 ≠ t) : N y = (t,a t) := by
  have e : N (t,next (a t)) = (t,prev (a t)) := by
    rcases demandOptions h t with e|⟨_,b⟩
    · exact e
    · rw [if_pos s] at b
      have d := (keyBounds f t (next (a t)) (N (t,next (a t)))).2.2 s
      omega
  have d := N.back (t,next (a t))
  rw [e] at d
  rcases cycle (a t) (N y).2 with j|j|j
  · exact Prod.ext hy j
  · have g := N.back y
    rw [show N y = (t,next (a t)) from Prod.ext hy j, e] at g
    exact False.elim (ne (congrArg Prod.fst g.symm))
  · have g := N.back y
    rw [show N y = (t,prev (a t)) from Prod.ext hy j, d] at g
    exact False.elim (ne (congrArg Prod.fst g.symm))
end Room
