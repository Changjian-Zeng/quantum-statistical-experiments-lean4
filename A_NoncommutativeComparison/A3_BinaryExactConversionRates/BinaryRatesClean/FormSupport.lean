import FormDescent
import LayerNorm
noncomputable section
namespace NearForms
open ExteriorPowers RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology


variable {I V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem form_support (T : V →ₗ[ℂ] W) (x : W) (e : W →ₗ[ℂ] ℂ) (he : e x = 1)
    (a : ℂ) (p : Seminorm ℂ V) (bound : ∀ v z, T v = z • x → ‖z*a‖ ≤ p v) :
    ∃ l : W →ₗ[ℂ] ℂ, l x = a ∧ ∀ v, ‖l (T v)‖ ≤ p v := by
  let S := (Submodule.span ℂ {x}).comap T
  let f : S →ₗ[ℂ] ℂ := a • ((e.comp T).comp S.subtype)
  have eq (v : S) (z : ℂ) (hz : T v = z • x) : f v = z*a := by
    change a * e (T v) = _
    rw [hz,map_smul,he,smul_eq_mul,mul_one,mul_comm]
  have hp (v : S) : ‖f v‖ ≤ p v := by
    obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp
      (show T v ∈ Submodule.span ℂ {x} from v.property)
    rw [eq v z hz.symm]
    exact bound _ _ hz.symm
  obtain ⟨g,ext,b⟩ := Module.Dual.exists_extension_of_le_seminorm S f hp
  have factor (v : V) (z : ℂ) (h : T v = z • x) : g v = z*a := by
    have m : v ∈ S := Submodule.mem_span_singleton.mpr ⟨z,h.symm⟩
    exact (ext ⟨v,m⟩).trans (eq ⟨v,m⟩ z h)
  obtain ⟨l,u,q⟩ := form_descent factor
  exact ⟨l,u,fun v => (congrArg norm (q v)).trans_le (b v)⟩

theorem atom_support (A : I → W) (x : W) (e : W →ₗ[ℂ] ℂ) (he : e x = 1)
    (a : ℂ) (t : I → ℝ) (hp : ∀ i, 0 ≤ t i)
    (bound : ∀ (J : Type) [Fintype J] (v : J → I) (r : J → ℂ) (z : ℂ),
      (∑ i, r i • A (v i)) = z • x → ‖z*a‖ ≤ ∑ i, ‖r i‖ * t (v i)) :
    ∃ l : W →ₗ[ℂ] ℂ, l x = a ∧ ∀ i, ‖l (A i)‖ ≤ t i := by
  classical
  let T := Finsupp.linearCombination ℂ A
  have b (v : I →₀ ℂ) (z : ℂ) (hz : T v = z • x) : ‖z*a‖ ≤ formWeight t hp v := by
    have h := bound (↥v.support) (fun i => i.val) (fun i => v i.val) z (by
      rw [← hz]
      exact Finset.sum_attach v.support (fun i => v i • A i))
    exact h.trans_eq (Finset.sum_attach v.support (fun i => ‖v i‖ * t i))
  obtain ⟨l,u,q⟩ := form_support T x e he a (formWeight t hp) b
  refine ⟨l,u,fun i => ?_⟩
  simpa only [T,Finsupp.linearCombination_single,one_smul,formWeight_single] using
    q (Finsupp.single i 1)

end NearForms
#print axioms NearForms.form_support
#print axioms NearForms.atom_support
