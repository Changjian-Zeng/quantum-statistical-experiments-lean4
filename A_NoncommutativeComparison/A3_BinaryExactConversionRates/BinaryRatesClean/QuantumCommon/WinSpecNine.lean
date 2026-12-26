import QuantumCommon.WinSpecScreen

/-! The same states pass the spectral screen at nine, fail a positive
threshold, and allow an exact conversion with a smallest auxiliary pair. -/

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000

theorem winSpec_nine_full :
    ∃ (A : Sq (Fin 3)) (B : Sq (Fin 2)) (J : Matrix (Fin 3) Unit ℂ)
      (L : Matrix (Fin 2) Unit ℂ),
      let X := ![A,J * Jᴴ]
      let Y := ![B,L * Lᴴ]
      State A ∧ State B ∧ Jᴴ * J = 1 ∧ Lᴴ * L = 1 ∧ BinScreen A B J L 9 ∧
      ¬ Exact X Y ∧
      (∀ i, IsQuantumState (X i)) ∧ (∀ i, IsQuantumState (Y i)) ∧
      (∃ t : ℝ, 0 < t ∧
        ¬ (Jᴴ * (A + t • 1)⁻¹ * J - Lᴴ * (B + t • 1)⁻¹ * L).PosSemidef) ∧
      (¬ ∃ T : Matrix (Fin 2) (Fin 3) ℂ, T * J = L ∧ (1 - T * Tᴴ).PosSemidef ∧
          (B - T * A * Tᴴ).PosSemidef) ∧
      Exact (fun i => X i ⊗ₖ binTwoAux i) (fun i => Y i ⊗ₖ binTwoAux i) ∧
      IsLeast {d : ℕ | ∃ C : Fin 2 → Sq (Fin d), (∀ i, IsQuantumState (C i)) ∧
        Exact (fun i => X i ⊗ₖ C i) (fun i => Y i ⊗ₖ C i)} 2 := by
  obtain ⟨x,y,u,v,a,b,r,hx,hy,tx,ty,hu,hv,hr,ha,hb,hx₀,hy₀,hi,⟨t,ht,hbad⟩,htwo⟩ :=
    binTwoSame
  have hs : State (realDiag x) := by
    refine ⟨realDiag_pos hx,?_⟩
    rw [realDiag, trace_diagonal, ← Complex.ofReal_sum, tx, Complex.ofReal_one]
  have ht' : State (realDiag y) := by
    refine ⟨realDiag_pos hy,?_⟩
    rw [realDiag, trace_diagonal, ← Complex.ofReal_sum, ty, Complex.ofReal_one]
  have hI : BinInterval (binEffects (binScalarColumn u)) (binEffects (binScalarColumn v)) a b :=
    fun z hz hzu => (binScalar_order u v).mpr (hi z hz hzu)
  have hno : ¬ Exact ![realDiag x,vecProj u] ![realDiag y,vecProj v] :=
    fun h => hbad.not_ge (binScalar_necessary hx hy hu hv h t ht)
  have hf : ¬ ((binScalarColumn u)ᴴ * (realDiag x + t • 1)⁻¹ * binScalarColumn u -
      (binScalarColumn v)ᴴ * (realDiag y + t • 1)⁻¹ * binScalarColumn v).PosSemidef := by
    rw [binScalar_resolvent _ hx ht, binScalar_resolvent _ hy ht, binScalar_order]
    exact hbad.not_ge
  have hd := binTwoAux_exact hx hy tx ty hu hv htwo
  refine ⟨_,_,_,_,hs,ht',binScalar_gram hu,binScalar_gram hv,
    winSpec_screen hx hy hr ha hb hx₀ hy₀ hI,?_,?_,?_,⟨t,ht,hf⟩,?_,?_,?_⟩
  · rw [binScalar_proj, binScalar_proj]
    exact hno
  · rw [binScalar_proj]
    exact binActivation_states hx tx hu
  · rw [binScalar_proj]
    exact binActivation_states hy ty hv
  · intro h
    exact hf ((binInterpolation hs.1.posSemidef ht'.1.posSemidef
      (binScalar_gram hu)).mpr h t ht)
  · rw [binScalar_proj, binScalar_proj]
    exact hd
  · rw [binScalar_proj, binScalar_proj]
    refine ⟨⟨binTwoAux,binTwoAux_states,hd⟩,?_⟩
    rintro d ⟨C,hc,h⟩
    simpa only [Fintype.card_fin] using binOne_card hc hc hno h

theorem winSpec_nine :
    ∃ (A : Sq (Fin 3)) (B : Sq (Fin 2)) (J : Matrix (Fin 3) Unit ℂ)
      (L : Matrix (Fin 2) Unit ℂ),
      State A ∧ State B ∧ Jᴴ * J = 1 ∧ Lᴴ * L = 1 ∧ BinScreen A B J L 9 ∧
      ¬ Exact ![A,J * Jᴴ] ![B,L * Lᴴ] := by
  obtain ⟨A,B,J,L,hA,hB,hJ,hL,hS,hN,_⟩ := winSpec_nine_full
  exact ⟨A,B,J,L,hA,hB,hJ,hL,hS,hN⟩

end QuantumCommon
