import FormSupport
import AtomComplex
import AtomTest
noncomputable section
namespace NearForms
open ExteriorPowers RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology

open LayerForms

theorem dual_of_fixed (h : Ordinary c g) [Nonempty X.D] {a θ : ℝ}
    (ha : 0 < a) (p : FixedLayers c X Y a θ) : DualLayers c X Y a θ := by
  intro n hn
  let d := Classical.choice (type_nonempty X.D n).to_subtype
  let e : Sq ↥(typeSet X.D n) →ₗ[ℂ] ℂ :=
    { toFun := fun A => A d d
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have unit : e 1 = 1 := Matrix.one_apply_eq d
  refine atom_support (fun v : Atom c X Y n => v.gram) _ e unit _
    (fun v => v.mass θ) (fun v => (v.mass_pos θ).le) ?_
  intro J fj v r z total
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (rpow_pos_of_pos (pow_pos ha _) θ).le]
  exact complex_bound h p hn v r z total

theorem dual_iff_fixed (h : Ordinary c g) [Nonempty X.D] {a θ : ℝ} (ha : 0 < a) :
    DualLayers c X Y a θ ↔ FixedLayers c X Y a θ :=
  ⟨fixed_of_dual,dual_of_fixed h ha⟩

theorem dual_threshold (h : Ordinary c g) (X Y : Packet L) [Nonempty X.D] [Nonempty Y.D]
    {z : ℝ} (hz : exp z < symRadius c g X / symRadius c g Y) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ DualLayers c X Y (exp z) θ := by
  obtain ⟨θ,ht,hu,q⟩ := layer_threshold h X Y hz
  exact ⟨θ,ht,hu,dual_of_fixed h (exp_pos _) q⟩

variable {I : Type*} {M : I → ∀ W : Packet L, Sq W.D}

def DualReading (c : L → ℝ) (M : I → ∀ W : Packet L, Sq W.D) : Prop :=
  ∀ X Y : Packet L, Nonempty X.D → Nonempty Y.D → ∀ z θ : ℝ, 0 < θ → θ ≤ 1 →
    DualLayers c X Y (exp z) θ → ∀ t : ℝ, t < z →
      ∃ i, exp t * topValue (M i) 1 Y ≤ topValue (M i) 1 X

theorem strict_of_dual (h : Ordinary c g) (p : DualReading c M) : StrictLayers c M := by
  intro X Y hx hy z θ ht hu q
  exact p X Y hx hy z θ ht hu (dual_of_fixed h (exp_pos z) q)

theorem dual_reading_iff (h : Ordinary c g) : DualReading c M ↔ StrictLayers c M := by
  refine ⟨strict_of_dual h,?_⟩
  intro p X Y hx hy z θ ht hu q
  exact p X Y hx hy z θ ht hu (fixed_of_dual q)

end NearForms
#print axioms NearForms.dual_of_fixed
#print axioms NearForms.dual_iff_fixed
#print axioms NearForms.dual_threshold
#print axioms NearForms.DualReading
#print axioms NearForms.strict_of_dual
#print axioms NearForms.dual_reading_iff
