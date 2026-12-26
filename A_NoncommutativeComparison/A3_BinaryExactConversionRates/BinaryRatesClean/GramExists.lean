import GramBase
import RayTraceBound

noncomputable section
namespace RayForms
open JointGrid CongruentForms Matrix QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 800000

variable {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X : Packet L}

theorem decomp_exists (c : L → ℝ) (g : Packet L → ℝ) (X : Packet L)
    {A : Sq X.D} (ha : A.PosSemidef) : ∃ a, Decomp c g X A a := by
  let U := CFC.sqrt A
  let u : Branch X := ⟨X,U,fun i => ((X.val i)⁻¹ * (U * X.val i * Uᴴ)).trace.re,
    fun i => (trace_bound (X.hp i) (X.hp i) U).1,
    fun i => (trace_bound (X.hp i) (X.hp i) U).2⟩
  have hu : u.gram = A := by
    change (CFC.sqrt A)ᴴ * CFC.sqrt A = A
    rw [form_root_self,CFC.sqrt_mul_sqrt_self _ ha.nonneg]
  exact ⟨u.val c g,hu ▸ Decomp.single c g u⟩

theorem decomp_lower [Nonempty X.D] (h : Ordinary c g) {b : ℝ}
    (p : Decomp c g X 1 b) : symRadius c g X ≤ b := by
  classical
  obtain ⟨I,fi,f,u,v⟩ := p
  have : Nonempty I := by
    by_contra! he
    simp at u
  exact (instrument_closed h X (fun i => (f i).Y) (fun i => (f i).U)
    (fun i => (f i).nn) (Or.inl u.symm) (fun i => (f i).le)).trans_eq v

end RayForms
#print axioms RayForms.decomp_exists
#print axioms RayForms.decomp_lower
