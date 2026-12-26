import Profile
namespace Room
open T I
variable {m v : Nat} {f : Formula m v} {M : Matching (Person m v)}
    {t : T m v} {a : I} {y : Person m v}

def localEdge (M : Matching (Person m v)) (t : T m v) (a : I) :=
  M (t,a) = (t,next a)
def Split (M : Matching (Person m v)) (t : T m v) := ∀ i, ¬ localEdge M t i
def helper (M : Matching (Person m v)) (t : T m v) (a : I) :=
  localEdge M t a ∨ (Split M t ∧ a = z)

def row (t : T m v) : Region (Person m v) := fun u => u.1 = t
def extra (t : T m v) (y : Person m v) : Region (Person m v) := fun u => u.1 = t ∨ u = y
def rest (t : T m v) (a : I) : Region (Person m v) := fun u => u.1 = t ∧ u.2 ≠ a
def Usable (f : Formula m v) (M : Matching (Person m v)) (t : T m v) (y : Person m v) :=
  ∃ i, gain f M (t,i) y ∧ ¬ localEdge M t (next i)

theorem splitOr (M : Matching (Person m v)) (t : T m v) :
    Split M t ∨ ∃ a, localEdge M t a := by
  by_cases h : ∃ a, localEdge M t a
  · exact .inr h
  · exact .inl (fun i e => h ⟨i,e⟩)

theorem chooseHelpers (M : Matching (Person m v)) :
    ∃ h : T m v → I, ∀ t, helper M t (h t) := by
  have a (t) : ∃ i, helper M t i := by
    rcases splitOr M t with e|⟨i,w⟩
    · exact ⟨z,.inr ⟨e,rfl⟩⟩
    · exact ⟨i,.inl w⟩
  exact ⟨_, fun t => Classical.choose_spec (a t)⟩

theorem reverseEdge (e : localEdge M t a) : M (t,next a) = (t,a) := by
  unfold localEdge at e
  rw [← e, M.back]

theorem released (e : localEdge M t a) (hy : y.1 ≠ t) (h : (M y).1 = t) :
    M y = (t,prev a) := by
  rcases cycle a (M y).2 with i|i|i
  · exact False.elim (hy (congrArg Prod.fst (M.inj ((Prod.ext h i).trans (reverseEdge e).symm))))
  · exact False.elim (hy (congrArg Prod.fst (M.inj ((Prod.ext h i).trans (Eq.symm e)))))
  · exact Prod.ext h i

-- In a split supply choose slot 0. In an unsplit one there is
-- only one possible external partner, regardless of its rank.
theorem blocker (e : helper M t a) :
    ∃ b, ∀ y : Person m v, y.1 ≠ t → (M y).1 = t → idx (M y).2 ≤ idx a → M y = (t,b) := by
  rcases e with e|⟨_,rfl⟩
  · exact ⟨prev a,fun _ ne h _ => released e ne h⟩
  · refine ⟨z,fun y _ h b => Prod.ext h (unique _ _ ?_)⟩
    change _ ≤ 0 at b
    change _ = 0
    omega

theorem freeThird (e : localEdge M t a) (h : (M (t,prev a)).1 = t) :
    M (t,prev a) = (t,prev a) := by
  rcases cycle a (M (t,prev a)).2 with j|j|j
  · have d := M.inj ((Prod.ext h j).trans (reverseEdge e).symm)
    exact False.elim ((npa a) (congrArg Prod.snd d.symm))
  · have d := M.inj ((Prod.ext h j).trans (Eq.symm e))
    exact False.elim ((pa a) (congrArg Prod.snd d))
  · exact Prod.ext h j

theorem splitSingle (e : Split M t) (a : I) (h : (M (t,a)).1 = t) : M (t,a) = (t,a) := by
  rcases cycle a (M (t,a)).2 with j|j|j
  · exact Prod.ext h j
  · exact False.elim (e a (Prod.ext h j))
  · have d := M.back (t,a)
    rw [show M (t,a) = (t,prev a) from Prod.ext h j] at d
    exact False.elim (e (prev a) (by rw [localEdge,np,d]))

theorem splitKey (f : Formula m v) (e : Split M t) (i : I) :
    key f t i (M (t,i)) = 13 ∨ key f t i (M (t,i)) = outside f i (M (t,i)) t := by
  by_cases h : (M (t,i)).1 = t
  · left; rw [splitSingle e i h, self_key]
  · right; rw [key,if_neg h]

theorem reserve (s : supply t = true) (e : localEdge M t a ∨ Split M t) :
    Can (gain f M) (rest t a) 2 := by
  have h : gain f M (t,next a) (t,prev a) := by
    rw [← nn a]
    apply first
    rcases e with e|e
    · rw [reverseEdge e,nn]; simp [Ne.symm (pa a)]
    · exact e _
  have j : gain f M (t,prev a) (t,next a) := by
    apply improve
    have k := pred_key f t (prev a)
    rw [pp,s,if_pos rfl] at k
    rw [k]
    by_cases b : (M (t,prev a)).1 = t
    · have eq : M (t,prev a) = (t,prev a) :=
        e.elim (fun u => freeThird u b) (fun u => splitSingle u _ b)
      rw [eq,self_key]; decide
    · rw [key, if_neg b]
      exact (keyBounds _ _ _ _).2.2 s
  exact (two (by simp) h j).grow (by rintro u (rfl|rfl) <;> simp [rest])

theorem takeHelper (h : Usable f M t y) (e : y.1 ≠ t) :
    Can (gain f M) (extra t y) 2 := by
  obtain ⟨i,hi,hn⟩ := h
  have g : gain f M (t,next i) (t,prev i) := by rw [← nn i]; exact first f hn
  refine ((one hi).add (one g) ?_).grow ?_
  · rintro u (rfl|rfl) h
    · simp [pair,Ne.symm (pa i),Ne.symm (na i)] at h
    · rcases h with rfl|rfl <;> exact e rfl
  · rintro u ((rfl|rfl)|(rfl|rfl)) <;> simp [extra]

theorem useUnsplit (e : localEdge M t a) (s : supply t = false)
    (w : key f t (next a) y < 11) : Usable f M t y := by
  refine ⟨next a, improve ?_, ?_⟩
  · have k := pred_key f t (next a)
    rw [pn,s,if_neg (by decide)] at k
    rw [reverseEdge e,k]; exact w
  · rw [nn,localEdge,np]
    intro h
    exact npa a (congrArg Prod.snd (M.inj ((reverseEdge e).trans h.symm)))

theorem singleGain (f : Formula m v) (M : Matching (Person m v)) (t : T m v) :
    Can (gain f M) (row t) 1 := by
  have d : ∃ a, ¬ localEdge M t a := by
    by_cases h : localEdge M t z
    · exact ⟨p,by
        intro e
        have := reverseEdge h
        change M (t,p) = (t,z) at this
        change M (t,p) = (t,x) at e
        simp [this] at e⟩
    · exact ⟨z,h⟩
  obtain ⟨a,h⟩ := d
  have g : gain f M (t,a) (t,next a) := first f h
  exact (one g).grow (by rintro u (rfl|rfl) <;> rfl)

end Room
