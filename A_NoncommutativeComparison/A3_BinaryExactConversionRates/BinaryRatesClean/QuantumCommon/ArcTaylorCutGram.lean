import QuantumCommon.ArcTaylorCutBasis
import QuantumCommon.ArcRootWordDual

/-! Faithfulness gives simultaneous dimension bounds on the graph
of two systems with equal shifted word traces. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Module
open scoped ComplexOrder
set_option maxHeartbeats 750000
variable {I J τ σ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {X : τ → Sq I} {Y : τ → Sq J} {u : τ}

omit [DecidableEq I] [DecidableEq J] in
theorem arcTaylorCut_projections {W : Submodule ℂ (Sq I × Sq J)}
    (h : ∀ p ∈ W, p.1 = 0 ↔ p.2 = 0) :
    finrank ℂ W ≤ min (Fintype.card I ^ 2) (Fintype.card J ^ 2) := by
  let a := (LinearMap.fst ℂ (Sq I) (Sq J)).comp W.subtype
  let b := (LinearMap.snd ℂ (Sq I) (Sq J)).comp W.subtype
  have ha : Function.Injective a := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    exact Subtype.ext (Prod.ext hv ((h v.val v.property).mp hv))
  have hb : Function.Injective b := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    exact Subtype.ext (Prod.ext ((h v.val v.property).mpr hv) hv)
  apply le_min
  · simpa [Sq,Module.finrank_matrix,sq] using LinearMap.finrank_le_finrank_of_injective ha
  · simpa [Sq,Module.finrank_matrix,sq] using LinearMap.finrank_le_finrank_of_injective hb

theorem arcTaylorCut_graph (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    (he : ∀ l, arcRootShifted X u l = arcRootShifted Y u l) :
    finrank ℂ (arcRootGraph X Y u) ≤ min (Fintype.card I ^ 2) (Fintype.card J ^ 2) := by
  apply arcTaylorCut_projections
  intro p hp
  have h : ArcRootLink X Y u p.1 p.2 := hp
  have hg := (h.star hx hy).gram hx hy he h
  constructor
  · intro ha
    rw [ha,conjTranspose_zero,Matrix.zero_mul,trace_zero] at hg
    exact arcRoot_gram_zero (mpow_posDef (hy u).1 _) hg.symm
  · intro hb
    rw [hb,conjTranspose_zero,Matrix.zero_mul,trace_zero] at hg
    exact arcRoot_gram_zero (mpow_posDef (hx u).1 _) hg

theorem arcTaylorCut_count (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    (he : ∀ l, arcRootShifted X u l = arcRootShifted Y u l) (e : σ → τ × ℤ)
    {m : ℕ} {L : Fin m → List σ}
    (hli : LinearIndependent ℂ (fun i => arcTaylorCut_pair
      (arcRootLetter X u ∘ e) (arcRootLetter Y u ∘ e) (L i))) :
    m ≤ min (Fintype.card I ^ 2) (Fintype.card J ^ 2) := by
  let w := fun i => arcTaylorCut_pair (arcRootLetter X u ∘ e) (arcRootLetter Y u ∘ e) (L i)
  have hs : Submodule.span ℂ (Set.range w) ≤ arcRootGraph X Y u := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change ArcRootLink X Y u (w i).1 (w i).2
    simpa only [indexWord,List.map_map,w,arcTaylorCut_pair] using
      ArcRootLink.word (X := X) (Y := Y) (u := u) ((L i).map e)
  have hd : finrank ℂ (Submodule.span ℂ (Set.range w)) = m :=
    (finrank_span_eq_card hli).trans (Fintype.card_fin _)
  exact hd.ge.trans ((Submodule.finrank_mono hs).trans (arcTaylorCut_graph hx hy he))

end QuantumCommon
