import SymbolEstimate
import RadiusCompletion
noncomputable section
namespace CommonForms
open NearForms
open ExteriorPowers RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology

variable {a θ : ℝ}

theorem symbol_character (h : Ordinary c g) [Nonempty Y.D] (ha : 0 < a)
    (p : DualLayers c X Y a θ) :
    ∃ f : graded c X Y θ →ₐ[ℂ] ℂ, a^θ ≤ ‖f ⟨firstSymbol X.D 1,first_mem h X Y θ 1⟩‖ ∧
      ∀ n : ℕ, ∀ hn : 0 < n, ∀ v : Atom c X Y n,
        ‖f ⟨symbol X.D n v.gram,symbol_mem h X Y θ n hn _⟩‖ ≤ v.mass θ := by
  let x : graded c X Y θ := ⟨firstSymbol X.D 1,first_mem h X Y θ 1⟩
  let t := carrierNorm (letterSet c X Y θ)
  have b (n : ℕ) (hn : 0 < n) : (a^θ)^n ≤ t (x^n) := by
    change (a^θ)^n ≤ heightAt (letterSet c X Y θ) ((x^n).val)
    rw [Subalgebra.coe_pow]
    exact symbol_estimate h ha p n hn
  have sm (z : ℂ) (w : graded c X Y θ) : t (z • w) ≤ ‖z‖ * t w :=
    height_scale _ z w.property
  obtain ⟨f,r,u⟩ := seminorm_character t sm x (rpow_pos_of_pos ha θ) b
  refine ⟨f,r,fun n hn v => ?_⟩
  exact (u _).trans (letter_control v hn θ).2

theorem common_power (h : Ordinary c g) [Nonempty Y.D] (ha : 0 < a)
    (p : DualLayers c X Y a θ) :
    ∃ s : ℂ, a^θ ≤ ‖s‖ ∧ PowerWitness c X Y θ s := by
  obtain ⟨f,r,u⟩ := symbol_character h ha p
  let B := graded c X Y θ
  let W := (firstSymbol X.D).codRestrict B.toSubmodule (first_mem h X Y θ)
  let e := f.toLinearMap.comp W
  refine ⟨e 1,r,e,rfl,fun n hn => ?_⟩
  let T := (symbol X.D n).codRestrict B.toSubmodule (symbol_mem h X Y θ n hn)
  refine ⟨f.toLinearMap.comp T,?_,u n hn⟩
  intro A
  let x : B := W A
  change f (T (symAct A n)) = f x ^ n
  rw [← map_pow]
  apply congrArg f
  apply Subtype.ext
  change symbol X.D n (symAct A n) = (x^n).val
  rw [Subalgebra.coe_pow]
  exact symbol_power A n

theorem common_vector (h : Ordinary c g) (X Y : Packet L) [Nonempty X.D] [Nonempty Y.D]
    {z : ℝ} (hz : exp z < symRadius c g X / symRadius c g Y) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∃ s : ℂ, (exp z)^θ ≤ ‖s‖ ∧ VectorWitness c X Y θ s :=
  power_threshold h hz fun _ _ _ p => common_power h (exp_pos _) p

end CommonForms
#print axioms CommonForms.symbol_character
#print axioms CommonForms.common_power
#print axioms CommonForms.common_vector
