import JointSites

noncomputable section
namespace LieMemory
open Matrix Module Filter Metric Topology MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder ContDiff
variable {d h : ℕ} {X : Fin h → Space d} {a : Fin h} {ε : ℝ}

def SmoothPulses (ε : ℝ) (P : PulseData X a) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (j : ι → Fin h) (b : ι → ℝ → ℝ),
    (∀ i, ContDiff ℝ ∞ (b i)) ∧
    (∀ i, tsupport (b i) ⊆ P.K) ∧
    Pairwise (fun i k => Disjoint (tsupport (b i)) (tsupport (b k))) ∧
    (∀ i t, b i t ∈ Set.Icc (0:ℝ) 1 ∧ b i t < ε) ∧
    ∀ t, P.Z t = ∑ i, b i t • siteVector X a (j i) (fun _ => 1) t

def smoothRatios (X : Fin h → Space d) (a : Fin h) (ε : ℝ) : Set (Space d) :=
  Set.range (fun P : {Q : PulseData X a // SmoothPulses ε Q} => endRatio P.val.line)

theorem smooth_empty (X : Fin h → Space d) (a : Fin h) (ε : ℝ) :
    SmoothPulses ε (PulseData.zero X a) := by
  refine ⟨Empty,inferInstance,Empty.elim,Empty.elim,fun i => i.elim,fun i => i.elim,
    fun i => i.elim,fun i => i.elim,?_⟩
  intro t
  simp [PulseData.zero]

end LieMemory
