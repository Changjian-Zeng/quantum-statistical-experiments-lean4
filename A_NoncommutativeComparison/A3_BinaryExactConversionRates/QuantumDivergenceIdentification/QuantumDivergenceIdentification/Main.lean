import QuantumDivergenceIdentification.GeneratorForms
import QuantumDivergenceIdentification.UniqueDomain
import QuantumDivergenceIdentification.TensorMass
import QuantumDivergenceIdentification.HalfFlag

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Set
open scoped ENNReal

open Matrix QuantumCommon QCert BlockDiagMemory NestTensor
open scoped Kronecker MatrixOrder ComplexOrder

open WordFixed Real
set_option maxHeartbeats 1300000

open ArcRates PinnedRates
open CatalystCenterPetz (asymptoticRateOf)

def generators (u : Rows) := family (shape (profile u))

def finitePart (f : Rows → ℝ≥0∞) (u : Rows) (x : Sector u) := (f x.val).toReal

theorem finite_law {f : Rows → ℝ≥0∞} (d : Physical f) (u : Rows) (hu : f u ≠ ⊤) :
    SectorLaw u (finitePart f u) := by
  have fin (x : Sector u) : f x.val ≠ ⊤ := by
    obtain ⟨z,h⟩ := seven_domains d
    exact (h _).mpr ((profile_iff (admissible z) (admissible x.val)).mp
      (((profile_iff (admissible z) (admissible u)).mpr ((h _).mp hu)).trans x.property))
  constructor
  · intro x y
    change (f (x.val.product y.val)).toReal = _
    rw [d.tensor,ENNReal.toReal_add (fin x) (fin y)]
    rfl
  · intro x y Φ e
    exact ENNReal.toReal_mono (fin x) (d.channel _ _ Φ e)

structure FiveDomains (u : Rows) : Prop extends SectorResult u (generators u) where
  allWeights : ∃ s : readingSpace u (generators u) → EReal, Continuous s ∧
    ∀ k : readingSpace u (generators u), binaryLaw (sectorFlag u) k.val (s k) ∧
      ∀ t, FlagLaw (sectorSystem u) (sectorFlag u) k.val t → t = s k
  halfTest : ∀ (k l : readingSpace u (generators u)) (s t : EReal),
    FlagLaw (sectorSystem u) (sectorFlag u) k.val s →
    FlagLaw (sectorSystem u) (sectorFlag u) l.val t →
    k.val (sectorFlag u (1/2) (sectorRef u) (sectorBlank u)) =
      l.val (sectorFlag u (1/2) (sectorRef u) (sectorBlank u)) → s = t
  generatorsLaw : ∀ f ∈ generators u, Homogeneous u f ∨ MinimumReading u f
  fromExtended : ∀ f, Physical f → f u ≠ ⊤ →
    finitePart f u = 0 ∨ (0 < (f u).toReal ∧
      Represented (sectorSystem u) (observed u (generators u)) (finitePart f u))
  fromMass : ∀ D : Sector u → ℝ, SectorLaw u D → D ≠ 0 →
    ∀ c : ℝ, c ≠ 0 → ∀ q, MassLaw u q → (∀ x, D x = c * Real.log (q 1 x)) →
      normalize (sectorSystem u) D ∈ readingSpace u (generators u)
  fromTensor : ∀ D : Sector u → ℝ, SectorLaw u D → D ≠ 0 →
    ∀ c : ℝ, c ≠ 0 → ∀ q, TensorMass u q → (∀ x, D x = c * Real.log (q 1 x)) →
      normalize (sectorSystem u) D ∈ readingSpace u (generators u)

theorem five_domains (u : Rows) (d : shape (profile u) ≠ .T) (o : shape (profile u) ≠ .O) :
    FiveDomains u := by
  have h : SectorInput u (generators u) := inputs_of_shape u d o
  obtain ⟨s,c,w,l⟩ := full_passage (sector_tests h) (sector_flags h)
  refine ⟨sector_result h,⟨s,c,fun k => ⟨w k,(l k).2⟩⟩,
    fun _ _ _ _ => half_determines (sector_tests h),generator_forms h,
    fun f g hu => sector_measure h (finite_law g u hu),?_,?_⟩
  · intro D a ne c hc q hq e
    exact mass_ordinary h a ((sector_measure h a).resolve_left ne).1 hc hq e
  · intro D a ne c hc q hq e
    exact tensor_ordinary h a ne hc hq e

structure OperationalResult (u y : Rows) : Prop where
  plain : NestOrder.span R (place u) (place y) = tableQuantumValue u.state y.state
  assisted : asymptoticRateOf (overlapBlocks u.val y.val) = tableQuantumValue u.state y.state
  infimum : tableQuantumValue u.state y.state =
    sInf (NestTensor.ratios (fun f : FullSet => f.val (place u)) (fun f => f.val (place y)))
  strict : 1 < tableQuantumValue u.state y.state → Large u.val y.val ∧ Catalytic u.val y.val
  weak : Large u.val y.val ∨ Catalytic u.val y.val → 1 ≤ tableQuantumValue u.state y.state
  same : Perturb y.val (fun _ _ _ Z => Large u.val Z) ↔ Perturb y.val (fun _ _ _ Z => Catalytic u.val Z)
  shifted : Perturb y.val (fun _ _ _ Z => Large u.val Z) ↔
    ∀ d : NestCompact.D, 1 < tableQuantumValue u.state
      (mixed_state (y.state 0) (y.state 1) d.property)
  dual : Perturb y.val (fun _ _ _ Z => Catalytic u.val Z) ↔
    ∀ f : M → ℝ≥0∞, Gauge R f → LowerLift f → f (place y) ≤ f (place u)
  weakRate : weakValue u.val (y.val 0) (y.val 1) = ⨅ d : NestCompact.D, ⨆ e : NestCompact.D,
    tableQuantumValue (mixed_state (u.state 0) (u.state 1) e.property)
      (mixed_state (y.state 0) (y.state 1) d.property)

theorem operational_result (u y : Rows) : OperationalResult u y := by
  obtain ⟨a,b,c⟩ := table_rates u.state y.state
  obtain ⟨e,g,h,i⟩ := perturbation u.state y.state
  exact ⟨a,b,c,above u.state y.state,necessary u.state y.state,e,g,h,i⟩

structure Complete : Prop where
  classification : ∀ f, Physical f → ∃! r : Region, ∀ y, f y ≠ ⊤ ↔ belongs (profile y) r
  realization : ∀ r : Region, ∃ f, Physical f ∧ ∀ y, f y ≠ ⊤ ↔ belongs (profile y) r
  terminal : ∀ f, Physical f → ∀ x : Rows, x.val 0 * x.val 1 = 0 → f x ≠ ⊤ → f = 0
  prepare : ∀ x y : Rows, belongs (profile y) (shape (profile x)) ↔
    ∃ n : ℕ, ∃ Φ : CPTPMap (Fin n → x.D) y.D, ∀ i : Fin 2,
      Φ.apply (tensorPowerMat (x.val i) n) = y.val i
  identification : ∀ u : Rows, shape (profile u) ≠ .T → shape (profile u) ≠ .O → FiveDomains u
  conversion : ∀ x y : Rows, OperationalResult x y

theorem complete_identification : Complete :=
  ⟨fun _ => unique_domain,each_domain,fun _ => orthogonal_zero,preparation,
   five_domains,operational_result⟩

end QuantumDivergenceIdentification
