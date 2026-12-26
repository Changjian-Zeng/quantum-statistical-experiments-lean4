import TargetSum
import FullAtom
import FullWord
noncomputable section
namespace TargetForms
open NearForms CommonForms
open ExteriorPowers RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology

open CircleLimits
variable {θ : ℝ} {s : ℂ}

def marker (u v : D → ℂ) (E : Type) [DecidableEq E] : Sq (D × E) :=
  vecMulVec (star u) v ⊗ₖ (1 : Sq E)

def TargetTest (p : L → ℝ) (G : L → Sq D) (Z : Sq D) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ j : (Fin n → D) → ℂ,
    ‖star j ⬝ᵥ (tensorPowerMat Z n *ᵥ j)‖ ≤ ∏ i, component (G i) n j ^ p i

theorem full_mass {n : ℕ} {J : Matrix (Fin n → Y.D) (Fin n → X.D) ℂ}
    (w : Atom c X Y n) (θ : ℝ) (hb : w.b = (J * Jᴴ).trace.re)
    (hs : ∀ i, w.s i = (J * tensorPowerMat (X.val i) n * Jᴴ *
      (tensorPowerMat (Y.val i) n)⁻¹).trace.re) :
    w.mass θ = ∏ i, component (augmented X Y i) n (fullVec n J) ^ enlarged θ c i := by
  rw [slot_mass]
  apply Finset.prod_congr rfl
  rintro (_|i) _
  · simp only [component,augmented,tensorPowerMat_one,one_mulVec,unpack_dot,full_unpack,
      Option.elim_none,hb]
  · simp only [component,augmented,full_trace,Option.elim_some,hs,ray_inverse (Y.hp i)]

theorem target_test (p : VectorWitness c X Y θ s) :
    ∃ u v : X.D → ℂ, star u ⬝ᵥ v = s ∧
      TargetTest (enlarged θ c) (augmented X Y) (marker u v Y.D) := by
  obtain ⟨u,v,e,b⟩ := p
  refine ⟨u,v,e,fun n hn j => ?_⟩
  obtain ⟨J,rfl⟩ := full_surjective X.D Y.D n j
  rw [marker,full_pair]
  by_cases hj : J = 0
  · simp only [hj,Matrix.zero_mul,zero_mulVec,star_zero,zero_dotProduct,norm_zero]
    exact Finset.prod_nonneg fun i _ =>
      Real.rpow_nonneg (component_nn (augmented_pos X Y i) _ _) _
  obtain ⟨w,hw,hb,hs⟩ := full_atom c X Y n J hj
  rw [← full_mass w θ hb hs,← hw]
  exact b n hn w

theorem target_bound {p : L → ℝ} {G : L → Sq D} {Z : Sq D}
    (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (a : ∀ i, (G i).PosDef)
    (d : TargetTest p G Z) (t : L → ℝ) (e : ∑ i, p i * t i = 0)
    (n : ℕ) (h : 0 < n) (j : (Fin n → D) → ℂ) :
    ‖star j ⬝ᵥ (tensorPowerMat Z n *ᵥ j)‖ ≤ (star j ⬝ᵥ (weightedSum p t G n *ᵥ j)).re := by
  rw [sum_form]
  exact (d n h j).trans (tilt_mean p t hn hs e n _ fun i => component_nn (a i) n j)
end TargetForms
#print axioms TargetForms.marker
#print axioms TargetForms.TargetTest
#print axioms TargetForms.full_mass
#print axioms TargetForms.target_test
#print axioms TargetForms.target_bound
