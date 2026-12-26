import Five
namespace Room
open I T
set_option grind.warning false
variable {m v : Nat} {M : Matching (Person m v)} {f : Formula m v}
    {k a b i : I} {c : Fin m}

theorem cannotBoth (e : localEdge M (F k) i) (j : I) (h : j ≠ i) :
    ¬ localEdge M (F k) j := by
  rcases cycle i j with rfl|rfl|rfl
  · contradiction
  · rw [localEdge, reverseEdge e,nn]
    simp [Ne.symm (pa i)]
  · rw [localEdge,np]
    intro he
    exact npa i (congrArg Prod.snd (M.inj ((reverseEdge e).trans he.symm)))

def patch (k b : I) (c : Fin m) (d : I) : Region (Person m v) :=
  fun y => y.1 = F k ∨ y = (F (prev k),z) ∨ y = (S p,b) ∨ y = (D c,d)

theorem reroute (h : Blocked f M k b) (e : localEdge M (F k) i) (c : Fin m) (d : I) :
    Can (gain f M) (patch k b c d) 3 := by
  have ne := pa k
  have g : gain f M (F (prev k),z) (F k,z) := by
    have w : M (F (prev k),z) ≠ (F (next (prev k)),z) := by rw [h.paired,np]; simp
    simpa using zNext (f := f) (h.left _) w
  by_cases iz : i = z
  · subst i
    have gx := h.free x (by decide) (cannotBoth e _ (by decide))
    have gp : gain f M (F k,p) (D c,d) := by
      apply improve
      have ee : M (F k,p) = (F k,z) := reverseEdge e
      rw [ee,dKey]
      simp [key,next,supply]
    have u := (one gx).add (one gp) (by simp [apart,pair])
    refine ((one g).add u ?_).grow ?_
    · simp [apart,pair,union] <;> grind
    · simp [pair,union,patch] <;> grind
  · have zwin := zPrev (f := f) (cannotBoth e z (Ne.symm iz)) (noThirdLink h.paired)
    have zedge := two (by simp) g zwin
    obtain ⟨j,jz,ji⟩ : ∃ j, j ≠ z ∧ j ≠ i := by
      cases i
      · contradiction
      · exact ⟨x,by decide,by decide⟩
      · exact ⟨p,by decide,by decide⟩
    have gx := h.free j jz (cannotBoth e j ji)
    refine (zedge.add (one gx) ?_).grow ?_
    · simp [apart,pair] <;> grind
    · simp [pair,union,patch] <;> grind

theorem six (f : Formula m v) (hu : helper M (S z) a) (hw : helper M (S p) b)
    (c : Fin m) (d : I) : Can (gain f M) (withD a b c d) 6 := by
  by_cases h : ∃ k i, localEdge M (F k) i
  · obtain ⟨k,i,e⟩ := h
    have u := dUse (f := f) e c d
    by_cases l : Usable f M (F (prev k)) (S p,b)
    · exact threeHelpers f hu (npa k) (na k) (pa k) l u
    by_cases r : Usable f M (F (next k)) (S p,b)
    · exact threeHelpers f hu (npa k).symm (pa k) (na k) r u
    have h := blocked hw l r
    have t := takeHelper (pUse (f := f) hu (next k)) (by simp)
    have ni := na k
    have pi := pa k
    have np' := npa k
    have q := t.add (px f h.left) (by simp [apart,extra,pair] <;> grind)
    refine (q.add (reroute h e c d) ?_).grow ?_
    · simp [apart,union,extra,pair,patch] <;> grind
    · rintro ⟨t',j⟩
      cases t' <;> simp [union,extra,pair,patch,withD,fans,isF] <;> grind
  · exact (allSplit f hu b (fun i j e => h ⟨i,j,e⟩)).grow (fun _ a => .inl a)

end Room
