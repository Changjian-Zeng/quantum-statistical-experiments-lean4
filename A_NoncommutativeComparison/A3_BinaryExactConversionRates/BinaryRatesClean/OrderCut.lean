import StrictClosure

noncomputable section
namespace ArcOrder
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert


open CircleRead ArcForms PeakForms SlopeForms DiskForms TargetForms SingleSign
open WordFixed QuantumCommon BlockDiagMemory RegularBridge WindowBridge
open ConsumerShift ConsumerResolvent ConsumerColumn

variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {Z : Fin 2 → Sq I} {B : Fin 2 → Sq O}

variable (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    {R : ℝ}

variable {S : Set ℝ} (law : ∀ r : ℝ, StrictAt Z B r ↔ r ∈ lowerBounds S)
include hz hy law

theorem cut_cap : S.Nonempty ↔ BddAbove (blockSlopes (plainBlocks Z B)) := by
  constructor
  · rintro ⟨s,g⟩
    exact ⟨s,fun _ b => (law _).mp (strict_from_closed hz hy (subset_closure b)) g⟩
  rintro ⟨x,u⟩
  by_contra! e
  let r := max 0 x
  have a : 0 ≤ r := le_max_left _ _
  have b : StrictAt Z B (r+1) := (law _).mpr (by simp [e])
  have i := (strict_closure hz hy (by positivity)).mp b
  have j : r+1 ≤ x := closure_minimal (t := Iic x) (fun _ g => u g) isClosed_Iic i
  linarith [show x ≤ r from le_max_right _ _]

theorem cut_optimum (c : BddAbove (blockSlopes (plainBlocks Z B))) :
    let P := sInf S
    IsLUB (blockSlopes (plainBlocks Z B)) P ∧ IsLUB (eventualRates (plainBlocks Z B)) P ∧
      Tendsto (QRate.best (plainBlocks Z B)) atTop (𝓝 P) ∧ StrictAt Z B P := by
  have : Nonempty O := by
    by_contra! e
    have a := (hy 0).2
    simp [Matrix.trace] at a
  let P := sInf S
  have e := (cut_cap hz hy law).mpr c
  have z : 0 ∈ lowerBounds S := (law _).mp (fun _ hr lt => (lt.not_ge hr).elim)
  have nn : 0 ≤ P := le_csInf e z
  have low : StrictAt Z B P := (law _).mpr (fun _ r => csInf_le ⟨0,z⟩ r)
  have cap : P ∈ upperBounds (blockSlopes (plainBlocks Z B)) :=
    fun _ g => le_csInf e ((law _).mp (strict_from_closed hz hy (subset_closure g)))
  obtain ⟨a,b,d⟩ := strict_limit
    (plain_stable Z B (fun i => (hz i).2) (fun i => (hy i).2)) nn cap low
  exact ⟨a,b,d,low⟩

omit hz hy in
theorem cut_test (U : Set ℝ) :
    (∀ R : ℝ, 0 ≤ R → R ∈ lowerBounds U → StrictAt Z B R) ↔
      ∀ x ∈ S, ∀ y : ℝ, x < y → ∃ u ∈ U, u < y := by
  constructor
  · intro g x a y lt
    have b : 0 ≤ x := (law _).mp (fun _ hr h => (h.not_ge hr).elim) a
    by_contra! e
    exact lt.not_ge ((law _).mp (g y (b.trans lt.le) (fun u v => e u v)) a)
  intro g R _ h
  apply (law _).mpr
  intro x a
  by_contra! e
  obtain ⟨u,v,lt⟩ := g x a R e
  exact lt.not_ge (h v)

end ArcOrder
#print axioms ArcOrder.cut_cap
#print axioms ArcOrder.cut_optimum
#print axioms ArcOrder.cut_test
