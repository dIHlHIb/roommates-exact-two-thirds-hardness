import FanKeys
namespace Room
open I T
variable {m v : Nat} {M : Matching (Person m v)} {f : Formula m v}
    {k a : I}

theorem noThirdLink (e : M (F (prev k),z) = (F (next k),z)) :
    ¬ zLink k z (M (F k,z)) := by
  have d := M.back (F (prev k),z)
  rw [e] at d
  rintro ⟨_,h|h⟩
  · have g := M.inj (h.trans e.symm)
    simp [Ne.symm (pa k)] at g
  · have g := M.inj (h.trans d.symm)
    simp [Ne.symm (na k)] at g

theorem zPair (f : Formula m v) (s : ∀ i, Split M (F i)) :
    ∃ i, gain f M (F i,z) (F (next i),z) ∧ gain f M (F (next i),z) (F i,z) := by
  by_cases h : ∃ i, M (F i,z) = (F (next i),z)
  · obtain ⟨i,h⟩ := h
    have e := M.back (F i,z)
    rw [h] at e
    refine ⟨next i,zNext (s _ _) (by rw [e,nn]; simp [Ne.symm (pa i)]),?_⟩
    have d : M (F (prev (prev i)),z) = (F (next (prev i)),z) := by simpa using e
    have g := zPrev (f := f) (s _ _) (noThirdLink d)
    simpa using g
  · refine ⟨z,zNext (s _ _) (fun e => h ⟨_,e⟩),?_⟩
    have b : ¬ zLink (next z) z (M (F (next z),z)) := by
      rintro ⟨_,u|u⟩
      · exact h ⟨_,u⟩
      · have d := M.back (F (next z),z)
        rw [u,pn] at d
        exact h ⟨_,d⟩
    simpa using zPrev (f := f) (s _ _) b

structure Blocked (f : Formula m v) (M : Matching (Person m v)) (k a : I) : Prop where
  left : Split M (F (prev k))
  right : Split M (F (next k))
  paired : M (F (prev k),z) = (F (next k),z)
  free : ∀ i, i ≠ z → ¬ localEdge M (F k) i → gain f M (F k,i) (S p,a)

theorem blocked (hw : helper M (S p) a)
    (hl : ¬Usable f M (F (prev k)) (S p,a)) (hr : ¬Usable f M (F (next k)) (S p,a)) :
    Blocked f M k a := by
  obtain ⟨b,limit⟩ := qLimit f hw
  have both (j) (h : j = prev k ∨ j = next k) :
      Split M (F j) ∧ ∀ i, M (F j,i) ∈ four m v b ∨ zLink j i (M (F j,i)) := by
    have n : ¬Usable f M (F j) (S p,a) := by rcases h with rfl|rfl <;> assumption
    have s : Split M (F j) := fun _ e => n (qUse e a)
    exact ⟨s,fun i => limit _ i (s _) (fun e => n ⟨i,e,s _⟩)⟩
  let L : List (Person m v) := [(F (prev k),p),(F (prev k),x),(F (next k),p),(F (next k),x)]
  have nd : L.Nodup := by simp [L,Ne.symm (npa k)]
  have mem (j i) (h : j = prev k ∨ j = next k) (e : i ≠ z) : M (F j,i) ∈ four m v b :=
    ((both j h).2 i).resolve_right (fun w => e w.1)
  have full (y : Person m v) (ne : y ∉ L) (g : M y ∈ four m v b) : False := by
    have h := map_distinct (List.nodup_cons.mpr ⟨ne,nd⟩) M (fun _ _ _ _ e => M.inj e)
    have d := size _ (four m v b) h (by
      intro u hu
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
      simp [L] at hj
      rcases hj with rfl|rfl|rfl|rfl|rfl
      · exact g
      · exact mem _ _ (.inl rfl) (by decide)
      · exact mem _ _ (.inl rfl) (by decide)
      · exact mem _ _ (.inr rfl) (by decide)
      · exact mem _ _ (.inr rfl) (by decide))
    simp [L,four] at d
  have l := both _ (.inl rfl)
  have r := both _ (.inr rfl)
  refine ⟨l.1,r.1,?_,?_⟩
  · have u := ((l.2 z).resolve_left (full _ (by simp [L]))).2
    have w := ((r.2 z).resolve_left (full _ (by simp [L]))).2
    rw [np,pp] at u
    rw [nn,pn] at w
    rcases u with u|u
    · rcases w with w|w
      · have d := M.back (F (next k),z)
        rwa [w] at d
      · have d := M.inj (u.trans w.symm); simp [Ne.symm (npa k)] at d
    · exact u
  · intro i ne ni
    apply Classical.byContradiction
    intro ng
    exact full _ (by simp [L,Ne.symm (na k),Ne.symm (pa k)])
      ((limit _ _ ni ng).resolve_right (fun e => ne e.1))

end Room
