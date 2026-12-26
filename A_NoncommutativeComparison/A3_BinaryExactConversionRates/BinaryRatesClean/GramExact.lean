import GramExists
import GramOps

noncomputable section
namespace RayForms
open JointGrid CongruentForms Matrix QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1000000

variable {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Z : Packet L}

theorem envelope_exact [Nonempty Z.D] (h : Ordinary c g) (V : Matrix Z.D X.D ℂ)
    (W : Matrix X.D Z.D ℂ) (r : V * W = 1) (l : W * V = 1)
    (e : ∀ i, V * X.val i * Vᴴ = Z.val i) :
    envelope c g X (Vᴴ * V) = symRadius c g Z := by
  let u : Branch X := ⟨Z,V,fun _ => 1,fun _ => zero_le_one,
    fun i => by rw [e i,one_smul]⟩
  have p : Decomp c g X (Vᴴ * V) (symRadius c g Z) := by
    simpa only [Branch.gram,Branch.val,u,weight_const h.degree one_pos,one_mul] using
      Decomp.single c g u
  refine le_antisymm (p.upper h) (le_csInf ⟨_,p⟩ ?_)
  intro b hb
  change Decomp c g X (Vᴴ * V) b at hb
  have f (i : L) : W * Z.val i * Wᴴ ≤ X.val i := by
    rw [← e i,← Matrix.mul_assoc,← Matrix.mul_assoc,l,Matrix.one_mul,
      Matrix.mul_assoc,← conjTranspose_mul,l,conjTranspose_one,Matrix.mul_one]
  have q := hb.pull (X := Z) W f
  rw [← Matrix.mul_assoc,← conjTranspose_mul,r,conjTranspose_one,Matrix.one_mul,r] at q
  exact decomp_lower h q

theorem envelope_identity (h : Ordinary c g) (X : Packet L) [Nonempty X.D] :
    envelope c g X 1 = symRadius c g X := by
  simpa only [conjTranspose_one,Matrix.one_mul] using
    (envelope_exact (X := X) (Z := X) h 1 1 (Matrix.one_mul _) (Matrix.one_mul _)
      (fun _ => by rw [conjTranspose_one,Matrix.one_mul,Matrix.mul_one]))

end RayForms
#print axioms RayForms.envelope_exact
#print axioms RayForms.envelope_identity
