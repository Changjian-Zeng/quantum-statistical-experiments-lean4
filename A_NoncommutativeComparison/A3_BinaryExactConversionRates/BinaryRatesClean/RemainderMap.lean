import PacketBase

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {Φ : CPTPMap I G}

theorem remaining_join (Φ : CPTPMap I G) :
    ∃ Ψ : CPTPMap (I ⊕ G) G, ∀ (A : Sq I) (B : Sq G),
      Ψ.apply (fromBlocks A 0 0 B) = Φ.apply A + B := by
  obtain ⟨Ψ,h⟩ := fcJoin Φ (CPTPMap.id G)
  refine ⟨Ψ,fun A B => ?_⟩
  rw [h,CPTPMap.id_apply]
  simp [fcLeft,fcRight,conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.mul_assoc,fromBlocks_mul_fromRows,fromCols_mul_fromRows]

theorem remaining_exact (a : Φ.apply (Z 1) = Y 1) (t ε : ℝ) :
    Exact (fun i => Matrix.fromBlocks ((if i = 0 then exp (-t) else 1-ε) • Z i)
      (0 : Matrix I G ℂ) 0 (if i = 0 then Y 0 - exp (-t) • Φ.apply (Z 0) else ε • Y 1)) Y := by
  obtain ⟨Ψ,h⟩ := remaining_join Φ
  refine ⟨Ψ,fun i => ?_⟩
  rw [h,← Complex.coe_smul,CPTPMap.apply_smul,Complex.coe_smul]
  fin_cases i
  · simp
  · simp [a,← add_smul]

theorem remaining_pos {d t : ℝ} (p : (Y 0).PosDef)
    (b : Φ.apply (Z 0) ≤ exp d • Y 0) (lt : d < t) :
    (Y 0 - exp (-t) • Φ.apply (Z 0)).PosDef := by
  have h := smul_le_smul_of_nonneg_left b (exp_pos (-t)).le
  rw [smul_smul, ← exp_add] at h
  have e : 0 < 1 - exp (-t + d) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have q := (p.smul e).add_posSemidef (Matrix.le_iff.mp h)
  rw [sub_smul,one_smul,sub_add_sub_cancel] at q
  exact q

end AnchorLift
#print axioms AnchorLift.remaining_join
#print axioms AnchorLift.remaining_exact
#print axioms AnchorLift.remaining_pos
