import Combine

namespace Room
open I T
set_option grind.warning false
variable {m v : Nat}

-- An explicit census for the denominator of the endpoint.
def people (m v : Nat) : List (Person m v) :=
  (triangles m v).map (fun t => (t,z)) ++
  (triangles m v).map (fun t => (t,p)) ++
  (triangles m v).map (fun t => (t,x))

theorem census (m v : Nat) :
    (people m v).Nodup ∧ (∀ y, y ∈ people m v) ∧ (people m v).length = 3*count m v := by
  have t : (triangles m v).Nodup := by
    unfold triangles
    refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr
      ⟨List.pairwise_append.mpr ⟨map_distinct (fin_nd _) _ (by simp),
        map_distinct (fin_nd _) _ (by simp),by simp⟩,
        map_distinct (fin_nd _) _ (by simp),?_⟩,by simp [List.Pairwise],?_⟩
    all_goals simp <;> grind
  constructor
  · unfold people
    refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr
      ⟨map_distinct t _ (by simp),map_distinct t _ (by simp),by simp⟩,
        map_distinct t _ (by simp),?_⟩
    simp; grind
  constructor
  · rintro ⟨u,i⟩
    cases i <;> simp [people,listed]
  · simp [people,card]; omega

-- Matching with worst score at most b, and a score of at least b
-- against every matching. Singles are allowed in both quantifiers.
def Optimum (f : Formula m v) (b : Nat) :=
  (∃ M, Resists f M (b+1)) ∧ ∀ M, ∃ N, AtLeast (gain f M) N b

theorem uniqueOptimum {f : Formula m v} {b k : Nat} (h : Optimum f b) (g : Optimum f k) :
    b = k := by
  obtain ⟨⟨M,hm⟩,lb⟩ := h
  obtain ⟨⟨N,hn⟩,lk⟩ := g
  obtain ⟨P,l,n,d,e⟩ := lb N
  obtain ⟨Q,r,w,t,j⟩ := lk M
  have u : ¬ k+1 ≤ l.length := fun h => hn P ⟨l,n,h,e⟩
  have a : ¬ b+1 ≤ r.length := fun h => hm Q ⟨r,w,h,j⟩
  omega

theorem yes (f : Formula m v) (h : Sat f) : Optimum f (2*count m v-1) := by
  refine ⟨?_,allStarts f⟩
  rw [Nat.sub_add_cancel (by unfold count; omega : 1 ≤ 2*count m v)]
  exact save f h

theorem no (f : Formula m v) (h : ¬Sat f) : Optimum f (2*count m v) :=
  ⟨⟨_,cap f (fun _ => z)⟩,unsatisfiable f h⟩

theorem endpoint (f : Formula m v) :
    Sat f ↔ ∃ M, Resists f M (2*(people m v).length/3) := by
  rw [(census m v).2.2,show 2*(3*count m v)/3 = 2*count m v by omega]
  constructor
  · exact save f
  · rintro ⟨M,h⟩
    apply Classical.byContradiction
    intro u
    obtain ⟨N,a⟩ := unsatisfiable f u M
    exact h N a

def positive : Formula 1 1 := fun _ _ => (0,true)
def opposite : Formula 2 1 := fun c _ => (0,decide (c.val = 0))
theorem satExample : Sat positive := ⟨fun _ => true, fun _ => ⟨z,rfl⟩⟩
theorem unsatExample : ¬ Sat opposite := by
  rintro ⟨a,h⟩
  obtain ⟨i,hi⟩ := h 0
  obtain ⟨j,hj⟩ := h 1
  change a 0 = true at hi
  change a 0 = false at hj
  simp [hi] at hj

theorem positiveValue : Optimum positive 17 := yes positive satExample
theorem oppositeValue : Optimum opposite 22 := no opposite unsatExample
theorem boundaryExample : ∃ M, Resists positive M 18 := (endpoint positive).mp satExample

#print axioms strict
#print axioms complete
#print axioms first
#print axioms census
#print axioms Can.add
#print axioms cap
#print axioms save
#print axioms privateUse
#print axioms falseUse
#print axioms blocked
#print axioms five
#print axioms six
#print axioms allStarts
#print axioms unsatisfiable
#print axioms uniqueOptimum
#print axioms yes
#print axioms no
#print axioms endpoint
#print axioms positiveValue
#print axioms oppositeValue
#print axioms boundaryExample
end Room
