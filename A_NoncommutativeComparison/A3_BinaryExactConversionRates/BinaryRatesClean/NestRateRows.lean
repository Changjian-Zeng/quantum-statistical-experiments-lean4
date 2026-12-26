import NestRateInfimum
import NestEqualLift

noncomputable section
namespace NestTensor
open Matrix QuantumCommon QCert BlockDiagMemory ArcRates Filter Topology
open scoped ENNReal MatrixOrder ComplexOrder Kronecker
open CatalystCenterPetz (asymptoticRateOf)
set_option maxHeartbeats 1800000
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}
open NestCompact NestOrder
variable (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    {r : ℝ}

structure Divergence (g : Rows → ℝ≥0∞) : Prop where
  trivial : ∀ a, a.val 0 = a.val 1 → g a = 0
  tensor : ∀ a b, g (a.product b) = g a + g b
  channel : ∀ {a b}, Exact a.val b.val → g b ≤ g a

theorem trivial_pair (x : Rows) (h : x.val 0 = x.val 1) : place x = 0 := by
  refine antisymm (drop _) ?_
  obtain ⟨Φ,p⟩ := constant_state_channel Unit _ (x.state 1)
  change R (place Rows.blank) (place x)
  apply place_exact.mpr
  refine ⟨Φ,fun i => ?_⟩
  change Φ.apply (1:Sq Unit) = x.val i
  rw [p,show (1:Sq Unit).trace = 1 by simp]
  fin_cases i <;> simp [h]

theorem on_rows {f : M → ℝ≥0∞} (hf : Gauge R f) : Divergence (f ∘ place) :=
  ⟨fun x h => by rw [Function.comp_apply,trivial_pair x h,hf.empty],
    fun x y => hf.sum (place x) (place y),fun h => hf.mono (place_exact.mpr h)⟩

theorem to_quotient {g : Rows → ℝ≥0∞} (hg : Divergence g) :
    ∃ f : M → ℝ≥0∞, Gauge R f ∧ ∀ a : Rows, f (place a) = g a := by
  let f : M → ℝ≥0∞ := Quotient.lift (s:=equivalence) g
    (fun a b h => le_antisymm (hg.channel h.2) (hg.channel h.1))
  refine ⟨f,⟨hg.trivial Rows.blank rfl,?_,?_⟩,fun a => rfl⟩
  · intro x y
    obtain ⟨a,rfl⟩ := place_surj x
    obtain ⟨b,rfl⟩ := place_surj y
    exact hg.tensor a b
  · intro x y h
    obtain ⟨a,rfl⟩ := place_surj x
    obtain ⟨b,rfl⟩ := place_surj y
    exact hg.channel (place_exact.mp h)

theorem universal_exact (hr : 0 < r) :
    ENNReal.ofReal r ≤ asymptoticRateOf (plainBlocks X Y) ↔
      ∀ g : Rows → ℝ≥0∞, Divergence g →
        ENNReal.ofReal r * g ⟨G,Y,hy⟩ ≤ g ⟨I,X,hx⟩ := by
  rw [exact_spectrum hx hy hr]
  constructor
  · intro h g hg
    obtain ⟨f,hf,w⟩ := to_quotient hg
    rw [← w,← w]
    exact h _ hf
  · exact fun h f hf => h _ (on_rows hf)

theorem universal_weak (hr : 0 < r) :
    ENNReal.ofReal r ≤ weakValue X (Y 0) (Y 1) ↔
      ∀ f : M → ℝ≥0∞, Gauge R f → LowerLift f →
        ENNReal.ofReal r * f (pack hy) ≤ f (pack hx) := by
  rw [weak_spectrum hx hy hr]
  exact ⟨fun h f hf a => h f hf ((lower_iff_lift hf).mpr a),
    fun h f hf a => h f hf ((lower_iff_lift hf).mp a)⟩

theorem regular_form {f : M → ℝ≥0∞} (hf : Gauge R f) :
    Gauge R (limitRead f) ∧ LowerLift (limitRead f) ∧
    IsGreatest {g : M → ℝ≥0∞ | LowerRow g ∧ g ≤ f} (limitRead f) ∧
    (LowerRow f ↔ limitRead f = f) := by
  refine ⟨limit_law hf,(lower_iff_lift (limit_law hf)).mp (limit_lower hf),
    lower_greatest hf,fun l => funext fun x => le_antisymm (limit_le hf x) (lower_le l x),?_⟩
  intro e
  exact e ▸ limit_lower hf

end NestTensor
#print axioms NestTensor.Divergence
#print axioms NestTensor.trivial_pair
#print axioms NestTensor.on_rows
#print axioms NestTensor.to_quotient
#print axioms NestTensor.universal_exact
#print axioms NestTensor.universal_weak
#print axioms NestTensor.regular_form
