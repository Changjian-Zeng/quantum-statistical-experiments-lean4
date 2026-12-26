import SlopeSufficiency
import AngleAssembly
import AngleExponent

noncomputable section
namespace BinaryReturn
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture FlagPowers FlagCriteria
open AngleAssembly SlopeSufficiency
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1750000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

/-- A common finite instrument for both rows at each individual slope.
The auxiliary is absent from these tests. -/
theorem classical_tests (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1) :
    (EverySlope X Y U V ↔ Extended (Sparse X Y) U V) ∧
    (EverySlope X Y U V ↔ Extended (ClassicalPair X Y) U V) ∧
    (EverySlope X Y U V ↔ ExactMixtures X Y U V) ∧
    (EverySlope X Y U V ↔ Conditions X Y U V) ∧
    (EverySlope X Y U V ↔ ∀ W s, WeakAt X Y U V W s) := by
  obtain ⟨a,b,c,_⟩ := real_slopes hx hy tx ty hu hv tu tv
  have n : EverySlope X Y U V → Conditions X Y U V :=
    fun h => classical_conditions hx hy hu tx ty tu tv (b.mpr h)
  exact ⟨a.symm,b.symm,c.symm,⟨n,fun k => k.2.2 V⟩,⟨fun h => (n h).2.2,fun k => k V⟩⟩

theorem nested_tests (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (e : Nested X Y) :
    (Extended (Pure X Y) U V ↔ EverySlope X Y U V) ∧
    (Extended (Pure X Y) U V ↔ Extended (Sparse X Y) U V) ∧
    (Extended (Pure X Y) U V ↔ Extended (ClassicalPair X Y) U V) ∧
    (Extended (Pure X Y) U V ↔ ExactMixtures X Y U V) ∧
    (Extended (Pure X Y) U V ↔ Conditions X Y U V) ∧
    (Extended (Pure X Y) U V ↔ ∀ W s, WeakAt X Y U V W s) := by
  have w := nested_iff_weak hx hy tx ty hu hv tu tv e
  obtain ⟨a,b,c,d,g⟩ := classical_tests hx hy tx ty hu hv tu tv
  exact ⟨w,w.trans a,w.trans b,w.trans c,w.trans d,w.trans g⟩

theorem relative_of_comparison (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (e : ¬ Nested X Y) (a : AdmissibleComparison X Y U V) : Relative X Y U V :=
  fun d hd hd' C hc s hs =>
    AngleExponent.of_admissible hx hy e tx ty hu hv tu tv a d hd hd' C hc s hs.1 hs.2

theorem relative_of_tests (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (e : ¬ Nested X Y) (a : AdmissibleTests X Y U V) : Relative X Y U V :=
  fun d hd hd' C hc s hs =>
    AngleExponent.of_tests hx hy e tx ty hu hv tu tv a d hd hd' C hc s hs.1 hs.2

theorem crossing_comparison (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (e : ¬ Nested X Y) :
    Extended (Pure X Y) U V ↔ AdmissibleComparison X Y U V :=
  ⟨fun a => (admissible_of_return hx hy e tx ty hu hv tu tv a).2,
   fun a => (crossing_test hx hy tx ty hu hv tu tv e).1.mpr
     (relative_of_comparison hx hy tx ty hu hv tu tv e a)⟩

theorem crossing_witness (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (e : ¬ Nested X Y) :
    Extended (Pure X Y) U V ↔ AdmissibleTests X Y U V :=
  ⟨fun a => (admissible_of_return hx hy e tx ty hu hv tu tv a).1,
   fun a => (crossing_test hx hy tx ty hu hv tu tv e).1.mpr
     (relative_of_tests hx hy tx ty hu hv tu tv e a)⟩

theorem crossing_tests (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (e : ¬ Nested X Y) :
    (Extended (Pure X Y) U V ↔ AdmissibleComparison X Y U V) ∧
    (Extended (Pure X Y) U V ↔ AdmissibleTests X Y U V) ∧
    (Extended (Pure X Y) U V ↔ Relative X Y U V) ∧
    (Extended (Pure X Y) U V ↔ LocalTests X Y U V) ∧
    (Extended (Pure X Y) U V ↔ FlagMixture.Path X Y U V) ∧
    (Extended (Pure X Y) U V ↔ Comparison X Y U V) ∧
    (Extended (Pure X Y) U V ↔ NoWitness X Y U V) := by
  have a := crossing_comparison hx hy tx ty hu hv tu tv e
  have b := crossing_witness hx hy tx ty hu hv tu tv e
  obtain ⟨r,l,k⟩ := crossing_test hx hy tx ty hu hv tu tv e
  have c := a.trans (AngleExponent.comparison_iff hx hy tx ty hu hv tu tv)
  exact ⟨a,b,r,l,r.trans k,c,c.trans (weak_iff hx hy e tx ty hu hv tu tv).symm⟩

end BinaryReturn
