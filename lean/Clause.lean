import Helpers
namespace Room
open T I
variable {m v : Nat} {f : Formula m v} {M : Matching (Person m v)}
    {c : Fin m} {a : I}

theorem privateKey (f : Formula m v) (c : Fin m) (a i : I) :
    key f (C c) i (D c,a) < 11 := by
  have := small a
  simp [key,outside,clauseKey]
  split <;> omega

theorem privateUse (e : helper M (D c) a) : Usable f M (C c) (D c,a) := by
  rcases splitOr M (C c) with h|⟨b,h⟩
  · obtain ⟨j,hj⟩ := blocker e
    by_cases w : Usable f M (C c) (D c,a)
    · exact w
    exfalso
    have bad (i) (ne : i ≠ x) : M (C c,i) = (D c,j) := by
      have le : key f (C c) i (M (C c,i)) ≤ 1 + idx a := by
        apply Nat.le_of_not_gt
        intro k
        exact w ⟨i,improve (by simpa [key,outside,clauseKey,ne] using k),h _⟩
      have ha := small a
      rcases splitKey f h i with u|u
      · omega
      rw [u,outside,clauseKey] at le
      split at le
      · rename_i d
        exact hj _ (by simp) d (by omega)
      · split at le
        · have g : 0 < literalKey (f c i).2 (M (C c,i)).2 := by
            cases (f c i).2 <;> cases (M (C c,i)).2 <;> decide
          simp only [ne, ↓reduceIte] at le
          split at le <;> omega
        · omega
    have := M.inj ((bad z (by decide)).trans (bad p (by decide)).symm)
    simp at this
  · exact useUnsplit h rfl (privateKey _ _ _ _)

def truth (i : I) : Bool := decide (i = x)
def Exposed (M : Matching (Person m v)) :=
  ∃ (u : Fin v) (i : I) (c : Fin m), Split M (V u) ∧ (M (V u,i)).1 = C c

theorem exposedGain {u : Fin v} {i : I} (e : (M (V u,i)).1 = C c) (a : I) :
    gain f M (V u,i) (S x,a) := by
  apply improve
  have := small a
  simp [key,outside,e]
  omega

theorem variableKey (f : Formula m v) (c : Fin m) (i j : I)
    (w : truth j ≠ (f c i).2) :
    key f (C c) i (V (f c i).1,j) < 11 := by
  cases a : (f c i).2 <;> cases j <;>
    simp [truth,a,key,outside,clauseKey,literalKey] at w ⊢ <;> split <;> decide

-- A split false clause uses position 2. A positive occurrence ranks
-- V1 before V0, which matters when slot 1 is the helper.
theorem splitVariable (h : Split M (C c)) (e : ¬Exposed M)
    (b : helper M (V (f c x).1) a) (w : truth a ≠ (f c x).2) :
    gain f M (C c,x) (V (f c x).1,a) := by
  apply improve
  let u := (f c x).1
  have k : key f (C c) x (V u,a) ≤ 2 := by
    cases s : (f c x).2 <;> cases a <;>
      simp [truth,s,u,key,outside,clauseKey,literalKey] at w ⊢
  rcases splitKey f h x with d|d
  · rw [d]; exact Nat.lt_of_le_of_lt k (by decide)
  by_cases g : (M (C c,x)).1 = V u
  · rcases b with b|⟨b,_⟩
    · have t := released b (y := (C c,x)) (by simp) g
      rw [t]
      cases s : (f c x).2 <;> cases a <;>
        simp [truth,s,u,key,outside,clauseKey,literalKey,prev] at w ⊢
    · exfalso
      refine e ⟨u,(M (C c,x)).2,c,b,?_⟩
      rw [show (V u,(M (C c,x)).2) = M (C c,x) from Prod.ext g.symm rfl,M.back]
  · rw [d,outside,clauseKey]
    rw [if_neg g]
    split <;> simp [u] at k ⊢ <;> omega

theorem falseUse (h : T m v → I) (bh : ∀ t, helper M t (h t)) (e : ¬ Exposed M)
    (unsat : ¬ Sat f) :
    ∃ (c : Fin m) (u : Fin v), Usable f M (C c) (V u,h (V u)) := by
  have d : ∃ c, ∀ i, truth (h (V (f c i).1)) ≠ (f c i).2 := by
    apply Classical.byContradiction
    intro no
    apply unsat
    refine ⟨fun u => truth (h (V u)), ?_⟩
    intro c
    apply Classical.byContradiction
    intro ne
    exact no ⟨c,fun i w => ne ⟨i,w⟩⟩
  obtain ⟨j,hj⟩ := d
  rcases splitOr M (C j) with s|⟨i,g⟩
  · exact ⟨j,(f j x).1,x,splitVariable s e (bh _) (hj x),s _⟩
  · exact ⟨j,(f j (next i)).1,useUnsplit g rfl (variableKey _ _ _ _ (hj _))⟩
end Room
