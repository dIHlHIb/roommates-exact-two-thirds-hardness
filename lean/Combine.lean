import Six
import Clause
import Upper
namespace Room
open I T
set_option grind.warning false
variable {m v : Nat} {M : Matching (Person m v)} {f : Formula m v}

def supplies (m v : Nat) : List (T m v) :=
  (List.finRange m).map D ++ (List.finRange v).map V ++ [S z,S p,S x]

theorem supND (m v : Nat) : (supplies m v).Nodup := by
  refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr
    ⟨map_distinct (fin_nd m) _ (by simp), map_distinct (fin_nd v) _ (by simp), by simp⟩,
    by simp [List.Pairwise],?_⟩
  simp; grind

def booked (h : T m v → I) : Region (Person m v) :=
  fun y => supply y.1 = true ∧ y.2 ≠ h y.1

def assigned (h : T m v → I) (r : Fin m → T m v) : Region (Person m v) :=
  fun y => ∃ i, y.1 = C i ∨ y = (r i,h (r i))

theorem internal (f : Formula m v) (h : T m v → I)
    (hs : ∀ t, supply t = true → localEdge M t (h t) ∨ Split M t) :
    Can (gain f M) (booked h) ((m+v+3)*2) := by
  have u (t) (ht : t ∈ supplies m v) : supply t = true := by
    simp [supplies] at ht
    cases t <;> simp_all [supply]
  have d := many (supplies m v) (fun t => rest t (h t)) (supND m v)
    (by simp [apart,rest]; grind) (fun t ht => reserve (f := f) (u t ht) (hs t (u t ht)))
  rw [show (supplies m v).length = m+v+3 by simp [supplies,Nat.add_assoc]] at d
  apply d.grow
  rintro y ⟨t,ht,e,g⟩
  exact ⟨e.symm ▸ u _ ht, by rw [e]; exact g⟩

theorem combine (h : T m v → I)
    (hs : ∀ t, supply t = true → localEdge M t (h t) ∨ Split M t)
    (r : Fin m → T m v) (sr : ∀ i, supply (r i) = true)
    (inj : ∀ i j, r i = r j → i = j)
    (can : ∀ i, Usable f M (C i) (r i,h (r i)))
    {A : Region (Person m v)} {n : Nat} (bonus : Can (gain f M) A n)
    (free : apart A (booked h)) (clear : apart A (assigned h r)) :
    ∃ N, AtLeast (gain f M) N ((m+v+3)*2 + m*2 + n) := by
  have ne (i j) : r i ≠ C j := by
    intro e
    have a := sr i
    rw [e] at a
    contradiction
  have t := many (List.finRange m) (fun i => extra (C i) (r i,h (r i))) (fin_nd m)
    (g := gain f M) (k := 2) (by
      intro i j hij
      have e := ne i j
      have w := ne j i
      have d : r i ≠ r j := fun a => hij (inj _ _ a)
      simp [apart,extra]; grind) (fun i _ => takeHelper (can i) (ne i i))
  have a : Can (gain f M) (assigned h r) (m*2) := by
    rw [List.length_finRange] at t
    exact t.grow (by rintro y ⟨i,_,e⟩; exact ⟨i,e⟩)
  have g := (internal f h hs).add a (by
    rintro y ⟨s,p'⟩ ⟨i,e|e⟩
    · rw [e] at s; contradiction
    · subst y; exact p' rfl)
  exact (g.add bonus (by rintro y (w|w) b; exact free y b w; exact clear y b w)).realize

def leftOver (h : T m v → I) := fans (m := m) (v := v) (h (S z)) (h (S p))

theorem fanFree (h : T m v → I) : apart (leftOver h) (booked h) := by
  rintro ⟨t,i⟩
  cases t <;> simp [leftOver,fans,isF,booked,supply] <;> grind

theorem fanClear (h : T m v → I) : apart (leftOver h) (assigned h D) := by
  rintro ⟨t,i⟩
  cases t <;> simp [leftOver,fans,isF,assigned] <;> grind

theorem allStarts (f : Formula m v) (M : Matching (Person m v)) :
    ∃ N, AtLeast (gain f M) N (2*count m v-1) := by
  obtain ⟨h,w⟩ := chooseHelpers M
  have g : Can (gain f M) (leftOver h) 5 := five f (w _) _
  rw [show 2*count m v-1 = (m+v+3)*2+m*2+5 by unfold count; omega]
  exact combine h (fun t _ => (w t).imp_right And.left) D (fun _ => rfl)
    (by simp) (fun _ => privateUse (w _)) g (fanFree h) (fanClear h)

theorem bonusVariable (f : Formula m v) (e : Exposed M) :
    ∃ N, AtLeast (gain f M) N (2*count m v) := by
  obtain ⟨u,i,c,s,e⟩ := e
  obtain ⟨h,w⟩ := chooseHelpers M
  let k : T m v → I := fun t => if t = V u then i else h t
  have hs (t) (_ : supply t = true) : localEdge M t (k t) ∨ Split M t := by
    by_cases a : t = V u
    · subst t; exact .inr s
    · rw [show k t = h t by simp [k,a]]; exact (w t).imp_right And.left
  have g : Can (gain f M) (leftOver k) 5 := by
    simp only [leftOver,k,reduceCtorEq,↓reduceIte]
    exact five f (w _) _
  have b := one (exposedGain (f := f) e (k (S x)))
  have d := g.add b (by
    rintro y hy (rfl|rfl) <;> simp [leftOver,fans,isF] at hy)
  rw [show 2*count m v = (m+v+3)*2+m*2+(5+1) by unfold count; omega]
  refine combine k hs D (fun _ => rfl) (by simp) ?_ d ?_ ?_
  · intro j; simp only [k,reduceCtorEq,↓reduceIte]; exact privateUse (w _)
  · rintro y (g'|rfl|rfl)
    · exact fanFree k _ g'
    all_goals simp [booked,k]
  · rintro y (g'|rfl|rfl)
    · exact fanClear k _ g'
    all_goals simp [assigned]

theorem unsatisfiable (f : Formula m v) (u : ¬ Sat f) (M : Matching (Person m v)) :
    ∃ N, AtLeast (gain f M) N (2*count m v) := by
  by_cases e : Exposed M
  · exact bonusVariable f e
  obtain ⟨h,w⟩ := chooseHelpers M
  obtain ⟨j,t,g⟩ := falseUse h w e u
  let r : Fin m → T m v := fun i => if i = j then V t else D i
  have d := six f (w (S z)) (w (S p)) j (h (D j))
  have sr (i) : supply (r i) = true := by unfold r; split <;> rfl
  rw [show 2*count m v = (m+v+3)*2+m*2+6 by unfold count; omega]
  refine combine h (fun t _ => (w t).imp_right And.left) r sr ?_ ?_ d ?_ ?_
  · intro i l; unfold r; split <;> split <;> simp_all only [reduceCtorEq,T.D.injEq] <;> grind
  · intro i
    by_cases a : i = j
    · subst i; simpa [r] using g
    · simpa [r,a] using (privateUse (f := f) (w (D i)))
  · rintro y (a|rfl)
    · exact fanFree h _ a
    · simp [booked]
  · rintro y (a|rfl) ⟨i,z'|z'⟩
    · rw [show y = (C i,y.2) from Prod.ext z' rfl] at a
      simp [fans,isF] at a
    · subst y
      unfold r at a
      split at a <;> simp [fans,isF] at a
    · contradiction
    · unfold r at z'; split at z' <;> simp at z' <;> grind
end Room
