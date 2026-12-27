import NxDegreeTrace

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing
open scoped Kronecker

variable {m g : ℕ} {D I O E : Type}
    [Fintype D] [DecidableEq D] [Nonempty D]
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype E] [DecidableEq E]

omit [Nonempty D] in
theorem degree_tape_channel {Φ : CPTPMap (Space m D I) (Fin m → D)}
    (hΦ : krausDegree g Φ.toCPMap) :
    ∃ G : CPTPMap (Space m D I) (Space m D Unit), KrausDegree g G.toCPMap ∧
      ∀ A, G.apply A = Φ.apply A ⊗ₖ (1 : Sq Unit) := by
  have ht : (TapeUnit Φ.toCPMap).krausSum = 1 := (tape_unit_gram _).trans Φ.trace_preserving
  refine ⟨⟨TapeUnit Φ.toCPMap,ht⟩,(degree_tape _).mpr hΦ,fun A => ?_⟩
  ext ⟨x,⟨⟩⟩ ⟨y,⟨⟩⟩
  rw [kroneckerMap_apply,Matrix.one_apply_eq,mul_one]
  exact tape_unit_apply Φ.toCPMap A x y

theorem degree_state {Φ : CPTPMap (Space m D I) (Space m D O)}
    (hΦ : KrausDegree g Φ.toCPMap) {Z : Sq I} (hz : IsQuantumState Z) :
    ∃ G : CPTPMap (Space m D Unit) (Space m D O), KrausDegree g G.toCPMap ∧
      ∀ A : Sq (Fin m → D), G.apply (A ⊗ₖ (1 : Sq Unit)) = Φ.apply (A ⊗ₖ Z) := by
  obtain ⟨Ψ,hΨ⟩ := constant_state_channel Unit Z hz
  refine ⟨_,degree_pre hΦ Ψ,fun A => ?_⟩
  rw [CPTPMap.comp_apply,kron_apply,CPTPMap.id_apply,hΨ,Matrix.trace_one,
    Fintype.card_unit,Nat.cast_one,one_smul]

theorem degree_plain {Φ : CPTPMap (Space m D I) (Fin m → D)}
    (hΦ : krausDegree g Φ.toCPMap) {Z : Sq I} (hz : IsQuantumState Z) :
    ∃ G : CPTPMap (Space m D Unit) (Space m D Unit), KrausDegree g G.toCPMap ∧
      ∀ A : Sq (Fin m → D),
        G.apply (A ⊗ₖ (1 : Sq Unit)) = Φ.apply (A ⊗ₖ Z) ⊗ₖ (1 : Sq Unit) := by
  obtain ⟨F,hF,he⟩ := degree_tape_channel hΦ
  obtain ⟨G,hG,hg⟩ := degree_state hF hz
  exact ⟨G,hG,fun A => (hg A).trans (he _)⟩

theorem degree_state_trace {Φ : CPTPMap (Space m D I) (Space m D (O × E))}
    (hΦ : KrausDegree g Φ.toCPMap) {Z : Sq I} (hz : IsQuantumState Z) :
    ∃ G : CPTPMap (Space m D Unit) (Space m D O), KrausDegree g G.toCPMap ∧
      ∀ (A : Sq (Fin m → D)) x y, G.apply (A ⊗ₖ (1 : Sq Unit)) x y =
        ∑ e : E, Φ.apply (A ⊗ₖ Z) (x.1,x.2,e) (y.1,y.2,e) := by
  obtain ⟨F,hF,he⟩ := degree_trace hΦ
  obtain ⟨G,hG,hg⟩ := degree_state hF hz
  refine ⟨G,hG,fun A x y => ?_⟩
  rw [hg,he]

end NoncommutingTargetRates
