import SharedProduct

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [LinearOrder I] {d n : ℕ} {X : I → Mat (Fin d)}
  {C g r t : ℝ}

set_option maxHeartbeats 1200000 in
theorem shared_third (hf : ∀ i, IsFaithfulState (X i)) (hgap : GapAt X C g)
    {F : WordFold d n} (hF : HasSquare F) (cover : CoversIntersections F)
    {w : I → ℝ} (hw : prior w)
    (h : ∀ s : Fin 3 → I, compatible X s → ∀ Z : Mat (Fin F.size),
      (∀ i, (foldedRows F X (s i) - Z).PosSemidef) → Z.trace.re ≤ exp (-r*n))
    (ht : exp (-r*n) < t) (hg : exp (-(C+g)*n) ≤ t)
    {i j k : I} (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) (hc : Commute (X i) (X j)) :
    let T := retainedProjector (folded_states F (fun i => (hf i).isQuantumState)) w t
    ((T i * T j) * T k).trace.re ^ 2 ≤ (F.size:ℝ) * exp (-g*n) := by
  let hx := fun i => (hf i).isQuantumState
  let T := retainedProjector (folded_states F hx) w t
  obtain ⟨_,_,_,_,hp,hi,hj,_⟩ := cover I X hx w t i j hc
  have pk := retained_positive (folded_states F hx) w t k
  by_cases ik : Commute (X i) (X k)
  · by_cases jk : Commute (X j) (X k)
    · have hs : compatible X ![i,j,k] := by
        constructor
        · intro u v he
          fin_cases u <;> fin_cases v <;> first | rfl | exact False.elim (a he) | exact False.elim (b he) | exact False.elim (c he) | exact False.elim (a he.symm) | exact False.elim (b he.symm) | exact False.elim (c he.symm)
        · intro u v
          fin_cases u <;> fin_cases v
          · exact Commute.refl _
          · exact hc
          · exact ik
          · exact hc.symm
          · exact Commute.refl _
          · exact jk
          · exact ik.symm
          · exact jk.symm
          · exact Commute.refl _
      have e := shared_vanish hf cover hw ![i,j,k] hs (h _ hs) ht
      change T i * T j * T k = 0 at e
      change (T i * T j * T k).trace.re ^ 2 ≤ _
      rw [e,trace_zero,Complex.zero_re,zero_pow (by decide : 2 ≠ 0)]
      positivity
    exact (shared_trace_mono hp pk hj).trans (shared_pair hf hgap hF hw jk hg)
  exact (shared_trace_mono hp pk hi).trans (shared_pair hf hgap hF hw ik hg)

end MultipleDecisions
