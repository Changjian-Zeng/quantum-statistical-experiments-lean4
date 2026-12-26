import ReturnPair

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory LieMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ I : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {b k : ℕ} {P : I → Matrix ι ι ℂ} {Q : I → Matrix κ κ ℂ} {S : I → Space b}

/-- The case with two rows allows nonorthogonal auxiliary states. -/
def pulseOverlap (S : I → Space b) : Prop :=
  (∃ x, x ≠ 0 ∧ ∀ i, x ∈ LinearMap.range (S i).mulVecLin) ∨
    ∃ e : Fin 2 ≃ I, S (e 0) * S (e 1) ≠ 0

theorem pulse_shortened_comparison
    (hp : ∀ i, IsFaithfulState (P i)) (hq : ∀ i, IsFaithfulState (Q i))
    (hs : ∀ i, IsQuantumState (S i)) (ho : pulseOverlap S)
    (h : RankExact k (fun i => P i ⊗ₖ S i) (fun i => Q i ⊗ₖ S i)) :
    faithfulComparison k P Q := by
  rcases ho with hshared | ⟨e,he⟩
  · exact shared_comparison (fun i => (hp i).1) (fun i => (hq i).1)
      ⟨b,S,fun i => (hs i).1,hshared,h⟩
  obtain ⟨Φ,hr,hΦ⟩ := h
  obtain ⟨r,hpos,A,ha,Ψ,hk,hΨ⟩ := pair_comparison
    (P := P ∘ e) (Q := Q ∘ e) (A := S ∘ e) (k := k)
    (fun i => hp _) (fun i => hq _) (fun i => hs _) he ⟨Φ,hr,fun i => hΦ _⟩
  refine ⟨r,hpos,A ∘ e.symm,fun i => ha _,Ψ,hk,fun i => ?_⟩
  simpa only [Function.comp_apply, e.apply_symm_apply] using hΨ (e.symm i)

/-- The reduced auxiliary is strictly positive. Its normalization is unnecessary. -/
theorem pulse_exact_restriction
    (hp : ∀ i, IsFaithfulState (P i)) (hq : ∀ i, IsFaithfulState (Q i))
    (hs : ∀ i, IsQuantumState (S i)) (ho : pulseOverlap S)
    (h : RankExact k (fun i => P i ⊗ₖ S i) (fun i => Q i ⊗ₖ S i)) :
    ∃ r : ℕ, 0 < r ∧ ∃ A : I → Space r, (∀ i, (A i).PosDef) ∧
      RankExact k (fun i => P i ⊗ₖ A i) (fun i => Q i ⊗ₖ A i) := by
  obtain ⟨r,hpos,A,ha,Ψ,hk,hΨ⟩ := pulse_shortened_comparison hp hq hs ho h
  refine ⟨r,hpos,A,ha,Ψ,hk,fun i => ?_⟩
  have he := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr (hΨ i))
  exact (sub_eq_zero.mp (he.trace_eq_zero_iff.mp (by
    rw [trace_sub,Ψ.apply_trace,trace_kronecker,trace_kronecker,
      (hp i).2,(hq i).2,sub_self]))).symm

theorem pulse_positive_return
    (hp : ∀ i, IsFaithfulState (P i)) (hq : ∀ i, IsFaithfulState (Q i))
    (hs : ∀ i, IsQuantumState (S i)) (ho : pulseOverlap S)
    (Φ : CPTPMap (ι × Fin b) (κ × Fin b))
    (hΦ : ∀ i, Φ.apply (P i ⊗ₖ S i) = Q i ⊗ₖ S i) :
    ∃ r : ℕ, 0 < r ∧ ∃ A : I → Space r, (∀ i, (A i).PosDef) ∧
      ∃ Ψ : CPTPMap (ι × Fin r) (κ × Fin r),
        ∀ i, Ψ.apply (P i ⊗ₖ A i) = Q i ⊗ₖ A i := by
  obtain ⟨r,hr,A,ha,Ψ,_,he⟩ := pulse_exact_restriction hp hq hs ho
    (k := Fintype.card (ι × Fin b)) ⟨Φ,fun j => rank_le_card_width _,hΦ⟩
  exact ⟨r,hr,A,ha,Ψ,he⟩

end QuantumCommon
