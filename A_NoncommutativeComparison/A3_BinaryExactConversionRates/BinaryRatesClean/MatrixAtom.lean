import SourceConclusion

noncomputable section
namespace CommonForms
open Matrix QuantumCommon QCert BlockDiagMemory JointGrid CongruentForms RayForms NearForms
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1050000

theorem matrix_bound {D : Type} [Fintype D] [DecidableEq D] {A B : Sq D}
    (ha : A.PosSemidef) (hb : B.PosDef) : ∃ t : ℝ, 0 < t ∧ A ≤ t • B := by
  obtain ⟨p,q⟩ := trace_dominate ha hb
  exact ⟨_, add_pos_of_nonneg_of_pos p one_pos,
    q.trans (smul_le_smul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      hb.posSemidef.nonneg)⟩

variable {L : Type} [Fintype L]

theorem matrix_atom (c : L → ℝ) (X Y : Packet L) (n : ℕ)
    (U : Matrix (Fin n → Y.D) ↥(typeSet X.D n) ℂ) :
    ∃ v : Atom c X Y n, v.U = U := by
  obtain ⟨b,hb,bound⟩ := matrix_bound (Matrix.posSemidef_conjTranspose_mul_self U)
    Matrix.PosDef.one
  choose s hs order using fun i => matrix_bound
    ((symAct_posDef (X.hp i) n).posSemidef.mul_mul_conjTranspose_same U)
    (tensorPowerMat_posDef (Y.hp i) n)
  exact ⟨⟨U,b,s,hb,bound,fun i => (hs i).le,order,weight_pos c hs⟩,rfl⟩

theorem atom_effect (c : L → ℝ) (X Y : Packet L) [Nonempty Y.D] (n : ℕ)
    (x : ↥(typeSet X.D n) → ℂ) :
    ∃ v : Atom c X Y n, v.gram = RayForms.effect x := by
  let y : Fin n → Y.D := fun _ => Classical.choice ‹Nonempty Y.D›
  let U : Matrix (Fin n → Y.D) ↥(typeSet X.D n) ℂ :=
    Matrix.of fun i j => if i = y then star (x j) else 0
  obtain ⟨v,ev⟩ := matrix_atom c X Y n U
  refine ⟨v, ?_⟩
  rw [Atom.gram,ev]
  ext i j : 1
  rw [Matrix.mul_apply, Finset.sum_eq_single y]
  · simp [U, RayForms.effect, vecMulVec_apply]
  · intro k _ ne
    simp [U, ne]
  · intro ho
    exact (ho (Finset.mem_univ _)).elim

end CommonForms

#print axioms CommonForms.matrix_bound
#print axioms CommonForms.matrix_atom
#print axioms CommonForms.atom_effect
