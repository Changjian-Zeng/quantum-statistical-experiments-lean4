import RayTensor

noncomputable section
namespace RayForms
open Matrix QuantumCommon QCert JointGrid CongruentForms ExteriorPowers
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 950000

def identPacket (L D : Type) [Fintype D] [DecidableEq D] : Packet L :=
  packetOf (fun _ => (1 : Sq D)) (fun _ => Matrix.PosDef.one)

variable {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}

theorem ident_reindex {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    (h : Ordinary c g) (e : D ≃ E) :
    symRadius c g (identPacket L D) = symRadius c g (identPacket L E) := by
  refine radius_reindex h e fun _ => ?_
  exact Matrix.submatrix_one_equiv e

theorem radius_identity (h : Ordinary c g) (D : Type) [Fintype D] [DecidableEq D]
    [Nonempty D] : symRadius c g (identPacket L D) = 1 := by
  refine Fintype.induction_empty_option
    (P := fun E _ => ∀ [DecidableEq E], Nonempty E → symRadius c g (identPacket L E) = 1)
    ?_ ?_ ?_ D ‹Nonempty D›
  · intro E F _ e ih _ ne
    classical
    let _ := Fintype.ofEquiv F e.symm
    rw [← ident_reindex h e]
    exact ih (ne.map e.symm)
  · intro _ ne
    exact (not_nonempty_iff.mpr (inferInstance : IsEmpty PEmpty) ne).elim
  intro E _ ih de _
  classical
  rcases isEmpty_or_nonempty E with he|ne
  · let e : Option E ≃ Unit := Fintype.equivOfCardEq (by simp)
    rw [ident_reindex h e]
    exact radius_unit h
  let e : E ⊕ Unit ≃ Option E := (Equiv.optionEquivSumPUnit E).symm
  have a : symRadius c g ((identPacket L E).sum (Packet.one L)) =
      symRadius c g (identPacket L (Option E)) := by
    refine radius_reindex h e fun _ => ?_
    change (1 : Sq (Option E)).submatrix e e = fromBlocks (1 : Sq E) 0 0 (1 : Sq Unit)
    rw [submatrix_one_equiv,fromBlocks_one]
  rw [← a,(ordinary_top h).add _ _ ne (show Nonempty Unit from inferInstance),
    ih ne,radius_unit h,max_self]

theorem radius_amplify (h : Ordinary c g) (Y : Packet L) [Nonempty Y.D] :
    symRadius c g (Y.prod (identPacket L Y.D)) = symRadius c g Y := by
  rw [prod_radius h,radius_identity h,mul_one]

end RayForms
#print axioms RayForms.identPacket
#print axioms RayForms.ident_reindex
#print axioms RayForms.radius_identity
#print axioms RayForms.radius_amplify