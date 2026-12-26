import JointScores
import WeightSeparate
import WeightHull
import WeightMargins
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

def Matching (p : L → ℝ) (w : L × L → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ (∑ i,w i = 1) ∧
    ∀ i, (∑ j,w (i,j)) + (∑ j,w (j,i)) = 2*p i

theorem matching_functional [Nonempty L] {p : L → ℝ} {G : L × L → Sq D} {x : D → ℂ}
    (nn : ∀ i, 0 ≤ p i) (tot : ∑ i, p i = 1) (g : ∀ k, (G k).PosDef)
    (b : PairedTest p G x) :
    ∃ w, Matching p w ∧ ∀ y ∈ scoreSet G x, 0 ≤ ∑ i, w i * y i := by
  let S := shiftSet p (scoreSet G x)
  have inc (y : L × L → ℝ) (hy : y ∈ scoreSet G x) : y ∈ S := by
    exact ⟨y,hy,0,by simp,by simp⟩
  have z : (0 : L × L → ℝ) ∈ S := inc 0 (Or.inl rfl)
  have a := weight_hull S z (shift_add p (score_add g x)) _ (shift_bound nn tot g b)
  obtain ⟨w,h,h1,u⟩ := weight_separate (convexHull ℝ S) (convex_convexHull ℝ S)
    (subset_convexHull ℝ S z) a
  have v (y) (hy : y ∈ S) := u y (subset_convexHull ℝ S hy)
  refine ⟨w,⟨h,h1,weight_margins p tot w h1 ?_⟩,fun y hy => v y (inc y hy)⟩
  intro t ht
  exact v _ ⟨0,Or.inl rfl,t,ht,by simp⟩

theorem matching_degrees [Nonempty L] {p : L → ℝ} {G : L × L → Sq D} {x : D → ℂ}
    (nn : ∀ i, 0 ≤ p i) (tot : ∑ i, p i = 1) (g : ∀ k, (G k).PosDef)
    (b : PairedTest p G x) :
    ∃ w, Matching p w ∧ AllDegrees w G x 1 := by
  obtain ⟨w,m,h⟩ := matching_functional nn tot g b
  refine ⟨w,m,fun n hn q => ?_⟩
  rw [one_pow,one_mul]
  have r (i) : degreePart w i = w i := by rw [degreePart,m.2.1,div_one]
  simp only [weightFactor,r]
  by_cases a : 0 < amplitude x n q
  · exact weight_exp w _ m.2.1 (fun i => score_positive (g i) a) a
      (h _ (Or.inr ⟨n,hn,q,a,rfl⟩))
  exact (le_of_not_gt a).trans (Finset.prod_nonneg fun i _ =>
    Real.rpow_nonneg (component_nn (g i) n q) _)

def JointWitness (c : L → ℝ) (X Y : Packet L) (θ : ℝ) (s : ℂ) : Prop :=
  ∃ u v : X.D → ℂ, star u ⬝ᵥ v = s ∧ ∃ w, Matching (enlarged θ c) w ∧
    AllDegrees w (doubled (augmented X Y)) (doubleVector u v Y.D) 1

theorem joint_witness (h : Ordinary c g) [Nonempty Y.D] {θ : ℝ} {s : ℂ}
    (ht : 0 < θ) (hu : θ ≤ 1) (b : VectorWitness c X Y θ s) :
    JointWitness c X Y θ s := by
  obtain ⟨u,v,e,p⟩ := vector_to_paired h ht hu b
  obtain ⟨hn,hs⟩ := enlarged_law h ht hu
  exact ⟨u,v,e,matching_degrees hn hs (doubled_pos (augmented_pos X Y)) p⟩

theorem joint_threshold (h : Ordinary c g) (X Y : Packet L) [Nonempty X.D] [Nonempty Y.D]
    {z : ℝ} (hz : exp z < symRadius c g X / symRadius c g Y) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∃ s : ℂ, (exp z)^θ ≤ ‖s‖ ∧ JointWitness c X Y θ s := by
  obtain ⟨θ,ht,hu,s,l,b⟩ := common_vector h X Y hz
  exact ⟨θ,ht,hu,s,l,joint_witness h ht hu b⟩
end TargetForms
#print axioms TargetForms.Matching
#print axioms TargetForms.matching_functional
#print axioms TargetForms.matching_degrees
#print axioms TargetForms.JointWitness
#print axioms TargetForms.joint_witness
#print axioms TargetForms.joint_threshold
