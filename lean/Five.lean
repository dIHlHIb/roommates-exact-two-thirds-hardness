import Blockers
namespace Room
open I T
set_option grind.warning false
variable {m v : Nat} {M : Matching (Person m v)} {f : Formula m v}
    {k a b : I} {c : Fin m}

def isF : T m v → Bool | F _ => true | _ => false
def fans (a b : I) : Region (Person m v) :=
  fun y => isF y.1 ∨ y = (S z,a) ∨ y = (S p,b)
def withD (a b : I) (c : Fin m) (d : I) : Region (Person m v) :=
  fun y => fans a b y ∨ y = (D c,d)

theorem px (f : Formula m v) (e : Split M (F k)) :
    Can (gain f M) (pair (F k,p) (F k,x)) 1 :=
  one (show gain f M (F k,p) (F k,x) from first f (e p))

theorem allSplit (f : Formula m v) (hu : helper M (S z) a) (b : I)
    (s : ∀ j, Split M (F j)) : Can (gain f M) (fans a b) 6 := by
  obtain ⟨i,e,d⟩ := zPair f s
  have r := takeHelper (pUse (f := f) hu (prev i)) (by simp)
  have t := (two (by simp [Ne.symm (na i)]) e d).add (px f (s i))
    (by simp [apart,pair])
  have ni := na i
  have pi := pa i
  have np' := npa i
  have u := t.add (px f (s (next i))) (by simp [apart,union,pair]; grind)
  refine (u.add r ?_).grow ?_
  · simp [apart,union,pair,extra]; grind
  · rintro ⟨t,j⟩
    cases t <;> simp [union,pair,extra,fans,isF] <;> grind

theorem five (f : Formula m v) (hu : helper M (S z) a) (b : I) :
    Can (gain f M) (fans a b) 5 := by
  by_cases h : ∃ k i, localEdge M (F k) i
  · obtain ⟨j,i,e⟩ := h
    have u := takeHelper (pUse (f := f) hu (next j)) (by simp)
    have w := takeHelper (qUse (f := f) e b) (by simp)
    have r := singleGain f M (F (prev j))
    have ni := na j
    have pi := pa j
    have np' := npa j
    have a₁ := u.add w (by simp [apart,extra]; grind)
    refine (a₁.add r ?_).grow ?_
    · simp [apart,union,extra,row]; grind
    · rintro ⟨t,j⟩
      cases t <;> simp [union,extra,row,fans,isF] <;> grind
  · exact (allSplit f hu b (fun i j e => h ⟨i,j,e⟩)).weaken (by decide)

theorem threeHelpers (f : Formula m v) (hu : helper M (S z) a)
    {i j k d : I} (ne : i ≠ j) (nj : i ≠ k) (nk : j ≠ k)
    (w : Usable f M (F j) (S p,b)) (g : Usable f M (F k) (D c,d)) :
    Can (gain f M) (withD a b c d) 6 := by
  have u := takeHelper (pUse (f := f) hu i) (by simp)
  have q := takeHelper w (by simp)
  have r := takeHelper g (by simp)
  have v₁ := u.add q (by simp [apart,extra]; grind)
  refine (v₁.add r ?_).grow ?_
  · simp [apart,union,extra]; grind
  · rintro ⟨t,l⟩
    cases t <;> simp [union,extra,withD,fans,isF] <;> grind
end Room
