import Helpers
namespace Room
open I T
variable {m v : Nat} {M : Matching (Person m v)} {f : Formula m v}
    {i j a b : I} {y : Person m v}

theorem pKey (f : Formula m v) (j i a : I) :
    key f (F j) i (S z,a) = 3+idx a := by simp [key,outside,fanKey]
theorem qKey (f : Formula m v) (j i a : I) :
    key f (F j) i (S p,a) = 6+idx a := by simp [key,outside,fanKey]
theorem dKey (f : Formula m v) (j i a : I) (c : Fin m) :
    key f (F j) i (D c,a) = 9 := by simp [key,outside,fanKey]

theorem qUse (e : localEdge M (F j) i) (b : I) :
    Usable f M (F j) (S p,b) :=
  useUnsplit e rfl (by rw [qKey]; have := small b; omega)

theorem dUse (e : localEdge M (F j) i) (c : Fin m) (b : I) :
    Usable f M (F j) (D c,b) :=
  useUnsplit e rfl (by rw [dKey]; decide)

def zLink (j i : I) (y : Person m v) :=
  i = z ∧ (y = (F (next j),z) ∨ y = (F (prev j),z))

theorem high (f : Formula m v) (ne : y ≠ (F j,next i))
    (h : key f (F j) i y ≤ 8) : zLink j i y ∨
    (y.1 = S z ∧ key f (F j) i y = 3+idx y.2) ∨
    (y.1 = S p ∧ key f (F j) i y = 6+idx y.2) := by
  by_cases a : y.1 = S z
  · exact .inr (.inl ⟨a, by rw [← pKey f j i y.2]; congr 1; exact Prod.ext a rfl⟩)
  by_cases b : y.1 = S p
  · exact .inr (.inr ⟨b, by rw [← qKey f j i y.2]; congr 1; exact Prod.ext b rfl⟩)
  left
  by_cases e : y.1 = F j
  · have d : y.2 ≠ next i := fun h => ne (Prod.ext e h)
    simp [key,e,d,supply] at h
    split at h <;> omega
  rw [key,if_neg e,outside,fanKey] at h
  split at h
  · rename_i d; exact ⟨d.1,.inl d.2⟩
  split at h
  · rename_i d; exact ⟨d.1,.inr d.2⟩
  split at h <;> split at h <;> try omega
  all_goals split at h <;> omega

theorem pUse (e : helper M (S z) a) (j : I) : Usable f M (F j) (S z,a) := by
  rcases splitOr M (F j) with h|⟨i,h⟩
  · obtain ⟨b,hb⟩ := blocker e
    by_cases w : Usable f M (F j) (S z,a)
    · exact w
    exfalso
    have bad (i : I) (ne : i ≠ z) : M (F j,i) = (S z,b) := by
      have d : key f (F j) i (M (F j,i)) ≤ 3+idx a := by
        apply Nat.le_of_not_gt
        intro k
        exact w ⟨i,improve (by rw [pKey]; exact k),h _⟩
      have := small a
      rcases high f (h i) (by omega) with u|⟨u,g⟩|⟨_,g⟩
      · exact False.elim (ne u.1)
      · exact hb _ (by simp) u (by omega)
      · omega
    have := M.inj ((bad p (by decide)).trans (bad x (by decide)).symm)
    simp at this
  · exact useUnsplit h rfl (by rw [pKey]; have := small a; omega)

-- Four possible blockers for w apart from a z pair and first choices.
def four (m v : Nat) (b : I) : List (Person m v) := [(S z,z),(S z,p),(S z,x),(S p,b)]

theorem qLimit (f : Formula m v) (e : helper M (S p) a) :
    ∃ b, ∀ j i, ¬ localEdge M (F j) i → ¬ gain f M (F j,i) (S p,a) →
      M (F j,i) ∈ four m v b ∨ zLink j i (M (F j,i)) := by
  obtain ⟨b,hb⟩ := blocker e
  refine ⟨b,?_⟩
  intro j i ne ng
  have d : key f (F j) i (M (F j,i)) ≤ 6+idx a := by
    apply Nat.le_of_not_gt
    intro k
    exact ng (improve (by rw [qKey]; exact k))
  have := small a
  rcases high f ne (by omega) with h|⟨h,_⟩|⟨h,g⟩
  · exact .inr h
  · left
    have w : M (F j,i) = (S z,(M (F j,i)).2) := Prod.ext h rfl
    rw [show M (F j,i) = (S z,(M (F j,i)).2) from w]
    cases (M (F j,i)).2 <;> simp [four]
  · left; rw [hb _ (by simp) h (by omega)]; simp [four]

theorem zNext (e : ¬ localEdge M (F j) z) (b : M (F j,z) ≠ (F (next j),z)) :
    gain f M (F j,z) (F (next j),z) := by
  apply improve
  have k : key f (F j) z (F (next j),z) = 1 := by simp [key,outside,fanKey]
  rw [k]
  apply Nat.lt_of_not_ge
  intro d
  rcases high f e (by omega) with ⟨_,h|h⟩|⟨_,g⟩|⟨_,g⟩
  · exact b h
  · rw [h] at d
    simp [key,outside,fanKey,Ne.symm (npa j)] at d
  all_goals omega

theorem zPrev (e : ¬ localEdge M (F j) z) (b : ¬ zLink j z (M (F j,z))) :
    gain f M (F j,z) (F (prev j),z) := by
  apply improve
  have k : key f (F j) z (F (prev j),z) = 2 := by
    simp [key,outside,fanKey,Ne.symm (npa j)]
  rw [k]
  apply Nat.lt_of_not_ge
  intro d
  rcases high f e (by omega) with h|⟨_,g⟩|⟨_,g⟩
  · exact b h
  all_goals omega

end Room
