import RealFamily

noncomputable section
namespace CircleRead

def Pieces (s : Set (Unit → ℂ)) : Prop :=
  ∃ a : Finset ℝ, ∀ w v : Unit → ℂ,
    (∀ t ∈ a, Complex.arg (w ()) ≤ t ↔ Complex.arg (v ()) ≤ t) → (w ∈ s ↔ v ∈ s)

def Steps {L : Type} (i : PhaseLabel L) : Prop := ∀ l, Pieces {w | i.pick w = l}

theorem pieces_empty : Pieces ∅ :=
  ⟨∅, fun _ _ _ => by simp⟩

theorem pieces_univ : Pieces Set.univ :=
  ⟨∅, fun _ _ _ => by simp⟩

theorem pieces_cut (t : ℝ) : Pieces {w : Unit → ℂ | Complex.arg (w ()) ≤ t} :=
  ⟨{t}, fun _ _ h => h t (Finset.mem_singleton_self _)⟩

variable {s t : Set (Unit → ℂ)}

theorem Pieces.compl (h : Pieces s) : Pieces sᶜ := by
  obtain ⟨a,p⟩ := h
  exact ⟨a, fun w v k => not_congr (p w v k)⟩

theorem Pieces.inter (h : Pieces s) (g : Pieces t) : Pieces (s ∩ t) := by
  obtain ⟨a,p⟩ := h
  obtain ⟨b,q⟩ := g
  refine ⟨a ∪ b, fun w v k => and_congr ?_ ?_⟩
  · exact p w v (fun r m => k r (Finset.mem_union.mpr (Or.inl m)))
  · exact q w v (fun r m => k r (Finset.mem_union.mpr (Or.inr m)))

theorem Pieces.union (h : Pieces s) (g : Pieces t) : Pieces (s ∪ t) := by
  simpa using (h.compl.inter g.compl).compl

theorem Pieces.diff (h : Pieces s) (g : Pieces t) : Pieces (s \ t) :=
  h.inter g.compl

theorem pieces_union {L : Type} [Fintype L] {s : L → Set (Unit → ℂ)}
    (h : ∀ i, Pieces (s i)) : Pieces (⋃ i, s i) := by
  unfold Pieces at h
  choose a p using h
  refine ⟨Finset.univ.biUnion a, fun w v k => ?_⟩
  rw [Set.mem_iUnion, Set.mem_iUnion]
  exact exists_congr fun i => p i w v fun r m =>
    k r (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, m⟩)

end CircleRead
#print axioms CircleRead.Pieces
#print axioms CircleRead.Steps
#print axioms CircleRead.pieces_empty
#print axioms CircleRead.pieces_univ
#print axioms CircleRead.pieces_cut
#print axioms CircleRead.Pieces.compl
#print axioms CircleRead.Pieces.inter
#print axioms CircleRead.Pieces.union
#print axioms CircleRead.Pieces.diff
#print axioms CircleRead.pieces_union
