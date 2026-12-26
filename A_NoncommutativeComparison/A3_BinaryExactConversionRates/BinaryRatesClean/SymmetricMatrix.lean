import MatrixPrefix

noncomputable section
namespace ExteriorPowers
open PeakForms TraceStates JointGrid CongruentForms BlockDiagMemory Matrix QCert

variable {L : Type} {M : ∀ X : Packet L, Sq X.D}

theorem compatible_symmetric (m : Compatible M) (X : Packet L) (n : ℕ) :
    M (symPacket X n) = symAct (M X) n := by
  have t : Links (X.tensor n) (symPacket X n) (symColumn X.D n) :=
    fun i => sym_range (X.val i) n
  rw [← compatible_corner m t (sym_iso X.D n), m.tensor]
  rfl

theorem symmetric_unitary {D : Type} [Fintype D] [DecidableEq D] {H : Sq D}
    (h : H.IsHermitian) (n : ℕ) :
    ∃ U : Sq ↥(typeSet D n), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      symAct H n = U * symAct (diagonal (fun i => (h.eigenvalues i : ℂ))) n * Uᴴ := by
  let V : Sq D := h.eigenvectorUnitary
  have u : Vᴴ * V = 1 := Unitary.coe_star_mul_self _
  have v : V * Vᴴ = 1 := Unitary.coe_mul_star_self _
  have d : H = V * diagonal (fun i => (h.eigenvalues i : ℂ)) * Vᴴ := h.spectral_theorem
  refine ⟨symAct V n, ?_, ?_, ?_⟩
  · rw [symAct_star, symAct_mul, u, symAct_one]
  · rw [symAct_star, symAct_mul, v, symAct_one]
  · rw [symAct_star, symAct_mul, symAct_mul]
    exact congrArg (fun A => symAct A n) d

end ExteriorPowers

#print axioms ExteriorPowers.compatible_symmetric
#print axioms ExteriorPowers.symmetric_unitary
