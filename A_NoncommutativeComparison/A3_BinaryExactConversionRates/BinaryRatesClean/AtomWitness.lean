import AtomMinor
import AtomSpan
import AtomPower
import DualThreshold
noncomputable section
namespace NearForms
open ExteriorPowers RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology


def bilinearForm (u v : D → ℂ) : Sq D →ₗ[ℂ] ℂ where
  toFun A := star u ⬝ᵥ (A *ᵥ v)
  map_add' A B := by rw [add_mulVec,dotProduct_add]
  map_smul' t A := by rw [smul_mulVec,dotProduct_smul]; rfl

def PowerWitness (c : L → ℝ) (X Y : Packet L) (θ : ℝ) (s : ℂ) : Prop :=
  ∃ f : Sq X.D →ₗ[ℂ] ℂ, f 1 = s ∧
    ∀ n : ℕ, 0 < n → ∃ F : Sq ↥(typeSet X.D n) →ₗ[ℂ] ℂ,
      (∀ A : Sq X.D, F (symAct A n) = (f A)^n) ∧
      ∀ w : Atom c X Y n, ‖F w.gram‖ ≤ w.mass θ

def VectorWitness (c : L → ℝ) (X Y : Packet L) (θ : ℝ) (s : ℂ) : Prop :=
  ∃ u v : X.D → ℂ, star u ⬝ᵥ v = s ∧ ∀ n : ℕ, 0 < n → ∀ w : Atom c X Y n,
    ‖star (w.U *ᵥ pureCoord n u) ⬝ᵥ (w.U *ᵥ pureCoord n v)‖ ≤ w.mass θ

theorem atom_eval (u v : X.D → ℂ) {n : ℕ} (w : Atom c X Y n) :
    bilinearForm (pureCoord n u) (pureCoord n v) w.gram =
      star (w.U *ᵥ pureCoord n u) ⬝ᵥ (w.U *ᵥ pureCoord n v) := by
  change star _ ⬝ᵥ ((w.Uᴴ * w.U) *ᵥ _) = _
  rw [← mulVec_mulVec,dotProduct_mulVec,← star_mulVec]

theorem power_iff_vector {θ : ℝ} {s : ℂ} (hs : s ≠ 0) :
    PowerWitness c X Y θ s ↔ VectorWitness c X Y θ s := by
  constructor
  · rintro ⟨f,e,p⟩
    obtain ⟨g,q,_⟩ := p 2 (by decide)
    obtain ⟨u,v,uv,k⟩ := atom_pair_of_square f (e.trans_ne hs) ⟨g,q⟩
    refine ⟨u,v,uv.trans e,fun n hn w => ?_⟩
    obtain ⟨F,law,dom⟩ := p n hn
    have eq : F = bilinearForm (pureCoord n u) (pureCoord n v) := by
      apply sym_ext n
      intro A
      rw [law,k]
      exact (pure_bilinear u v A n).symm
    rw [← atom_eval,← eq]
    exact dom w
  · rintro ⟨u,v,e,p⟩
    refine ⟨bilinearForm u v,?_,fun n hn =>
      ⟨bilinearForm (pureCoord n u) (pureCoord n v),fun A => pure_bilinear u v A n,?_⟩⟩
    · change star u ⬝ᵥ ((1 : Sq X.D) *ᵥ v) = _
      rwa [Matrix.one_mulVec]
    · intro w
      rw [atom_eval]
      exact p n hn w

end NearForms
#print axioms NearForms.bilinearForm
#print axioms NearForms.PowerWitness
#print axioms NearForms.VectorWitness
#print axioms NearForms.atom_eval
#print axioms NearForms.power_iff_vector
