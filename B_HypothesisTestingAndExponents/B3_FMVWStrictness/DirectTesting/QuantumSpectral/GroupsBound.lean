import QuantumSpectral.GroupsSupport

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {d m n : ℕ}

variable {T : Set (Space d)} {G B : Space d}

theorem bare_common_upper (ps : ∀ Z ∈ T, Z.PosSemidef) (pg : G ∈ bareRegion T)
    (pb : B.PosSemidef) (ub : ∀ Z ∈ T, Z ≤ B) : G ≤ B := by
  apply (bare_singleton_iff pb pg.1).mp
  refine ⟨pg.1,?_⟩
  intro n f hf
  obtain ⟨⟨Z,hz⟩,e⟩ := pg.2 n f hf
  exact ⟨⟨B,rfl⟩,e.trans (hf.order (ps Z hz) pb (ub Z hz))⟩

theorem bare_le_one (ht : StateFamily T) (hg : G ∈ bareRegion T) : G ≤ 1 :=
  bare_common_upper (fun Z hz => (ht.2 Z hz).1) hg PosSemidef.one
    (fun Z hz => Matrix.le_iff.mpr (state_effect (ht.2 Z hz).1 (ht.2 Z hz).2).2)

end QuantumSpectral

#print axioms QuantumSpectral.bare_common_upper
#print axioms QuantumSpectral.bare_le_one
