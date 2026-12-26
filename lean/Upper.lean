import Start
namespace Room
open I T
variable {m v : Nat} {f : Formula m v} {a : Assignment v} {b : Fin m → I}
    {N : Matching (Person m v)}

def pool (m v : Nat) : List (T m v) := (List.finRange m).map D ++ [S z,S p]
def needs (m v : Nat) : List (T m v) := (List.finRange m).map C ++ [F z,F p,F x]

theorem needs_nd (m v : Nat) : (needs m v).Nodup := by
  unfold needs
  refine List.pairwise_append.mpr ⟨map_distinct (fin_nd m) _ (by simp), by simp [List.Pairwise], ?_⟩
  simp

theorem external {a : T m v → I} (h : Full f a N) (t : T m v)
    (hgood : key f t (prev (a t)) (other t,prev (a (other t))) < 11)
    (s : supply t = false) :
    outside f (next (a t)) (N (t,next (a t))) t ≤ 11 := by
  rcases demandOptions h t with e|⟨_,k⟩
  · have d := N.back (t,next (a t))
    rw [e] at d
    have g := (necessary (h t _ (pa _))).1
    change _ ≤ key _ _ _ (play a _) at g
    rw [d,play_c] at g
    have w := pred_key f t (prev (a t))
    rw [pp,s] at w
    rw [w] at g
    simp at g; omega
  · simpa [s] using k

theorem clauseNeeds (h : Full f (assignmentSlot a b) N) (i : Fin m)
    (tr : a (f i (b i)).1 = (f i (b i)).2) :
    (N (C i, next (assignmentSlot a b (C i)))).1 = D i := by
  have w := external h (C i) (by
    simp [assignmentSlot, key, other, outside, clauseKey,prev,idx]
    split <;> decide) rfl
  simp only [outside, assignmentSlot, np] at w ⊢
  by_cases d : (N (C i,b i)).1 = D i
  · exact d
  rw [clauseKey, if_neg d] at w
  split at w
  · rename_i eq
    have e := release h (t := V (f i (b i)).1) rfl eq (by simp)
    rw [e] at w
    simp only [assignmentSlot,tr] at w
    cases hs : (f i (b i)).2 <;> simp [hs,literalKey] at w
  · omega

theorem fanNeeds (h : Full f (assignmentSlot a b) N) (i : I) :
    (N (F i,next (assignmentSlot a b (F i)))).1 ∈ pool m v := by
  have w := external h (F i) (by
    cases i <;> simp [assignmentSlot, key, other, outside, fanKey,prev,idx]) rfl
  simp only [outside, assignmentSlot, next] at w ⊢
  generalize e : N (F i,p) = y at w ⊢
  obtain ⟨t,j⟩ := y
  cases t with
  | D c => simp [pool]
  | S k =>
    cases k with
    | z | p => simp [pool]
    | x =>
      have eq := release h (t := S x) rfl (congrArg Prod.fst e) (by simp)
      rw [e] at eq
      have : j = p := congrArg Prod.snd eq
      subst j
      simp [fanKey] at w
  | _ => simp [fanKey] at w

theorem save (f : Formula m v) (hs : Sat f) :
    ∃ M, Resists f M (2*count m v) := by
  obtain ⟨a,ha⟩ := hs
  let b := fun c => Classical.choose (ha c)
  let slot := assignmentSlot a b
  refine ⟨start slot, ?_⟩
  intro N alt
  have h := saturation alt
  let who := fun t => (t,next (slot t))
  let target := fun t => (N (who t)).1
  have inPool : ∀ t ∈ needs m v, target t ∈ pool m v := by
    intro t ht
    simp [needs] at ht
    rcases ht with ⟨i,rfl⟩|rfl|rfl|rfl
    · have w : target (C i) = D i := clauseNeeds h i (Classical.choose_spec (ha i))
      simp [w,pool]
    all_goals exact fanNeeds h _
  have eq : ∀ t ∈ needs m v, N (who t) = (target t, slot (target t)) := by
    intro t ht
    have u := inPool t ht
    apply release h _ rfl
    · change t ≠ target t
      simp [needs] at ht
      simp [pool] at u
      rcases ht with ⟨i,rfl⟩|rfl|rfl|rfl <;>
        rcases u with ⟨j,e⟩|e|e <;> simp [← e] <;> try simp [e]
    · change supply (target t) = true
      simp [pool] at u
      rcases u with ⟨j,e⟩|e|e
      · rw [← e]; rfl
      all_goals rw [e]; rfl
  have nd := map_distinct (needs_nd m v) target (by
    intro i hi j hj e
    have g := eq i hi
    rw [e, ← eq j hj] at g
    exact congrArg Prod.fst (N.inj g))
  have bd := size _ (pool m v) nd (by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact inPool _ hi)
  simp [needs,pool] at bd
end Room
