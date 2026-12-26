import GeometricTesting
import PetzSections
import DirectRadial
import QuantumSpectral.GeometricCut
import QuantumSpectral.CharacterQuotient
import QuantumSpectral.SliceCharacter
import QuantumSpectral.GlueClosure

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology

variable {m : ℕ} {A B : Space m} {X Y : Fin 2 → Space m}

/-- The logarithm uses the original trace, including for subnormalized means. -/
def petzThreshold (A B : Space m) (r : ℝ) : EReal :=
  ⨆ a ∈ Ioo (0:ℝ) 1, (( (-(1-a)*r -
    Real.log (matPosRpow A a * matPosRpow B (1-a)).trace.re) / a : ℝ) : EReal)

/-- The two interpolation parameters are chosen before taking the supremum in the order. -/
def x168 (X Y : Fin 2 → Space m) (r : ℝ) : EReal :=
  ⨅ s ∈ Icc (0:ℝ) 1, ⨅ t ∈ Icc (0:ℝ) 1, petzThreshold (testingArc X s) (testingArc Y t) r

theorem x168_petz (X Y : Fin 2 → Space m) (r : ℝ) :
    x168 X Y r = ⨅ s ∈ Icc (0:ℝ) 1, ⨅ t ∈ Icc (0:ℝ) 1, ⨆ a ∈ Ioo (0:ℝ) 1,
      (((a-1)/a * (r -
        Real.log (matPosRpow (testingArc X s) a *
          matPosRpow (testingArc Y t) (1-a)).trace.re / (a-1)) : ℝ) : EReal) := by
  unfold x168 petzThreshold
  refine iInf_congr fun s => iInf_congr fun _ => iInf_congr fun t => iInf_congr fun _ =>
    iSup_congr fun a => iSup_congr fun ha => ?_
  apply congrArg (fun z : ℝ => (z : EReal))
  have h : a - 1 ≠ 0 := sub_ne_zero.mpr ha.2.ne
  have hn := ha.1.ne'
  field_simp
  ring

theorem testingArc_endpoint (hx : ∀ i, (X i).PosDef) (i : Fin 2) :
    ∃ s ∈ Icc (0:ℝ) 1, testingArc X s = X i := by
  fin_cases i
  · exact ⟨1,right_mem_Icc.mpr zero_le_one,reg_arc_one (hx 1) (hx 0)⟩
  · exact ⟨0,left_mem_Icc.mpr zero_le_one,reg_arc_zero (hx 1) (hx 0)⟩

theorem testing_path_cut (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef)
    (o : Bool) (d r : ℝ) :
    (d:EReal) < direct (repeated X) (repeated Y) o r ↔
      pathRadius (range X) (range Y) d r < 1 := by
  refine ⟨direct_path_gap hx hy,fun h => ?_⟩
  have ext := slice_of_character (character_interpolation_of_shilov Interpolation.shilov) m
  have hs : ∀ A ∈ range X, A.PosDef := forall_mem_range.mpr hx
  have ht : ∀ B ∈ range Y, B.PosDef := forall_mem_range.mpr hy
  have ks := (finite_range X).isCompact
  have kt := (finite_range Y).isCompact
  obtain ⟨_,_,_,_,lo,_⟩ := path_lower ks kt (range_nonempty X) (range_nonempty Y) hs ht d r
  obtain ⟨q,hq,q1⟩ := exists_between h
  obtain ⟨C,hc,b⟩ := path_decompose ext ks kt (range_nonempty X) (range_nonempty Y) hs ht hq
  rw [direct_lt,geometric_cut X Y hx hy]
  refine ⟨q,lo.trans_lt hq,q1,C,hc,?_⟩
  cases o
  · exact Eventually.of_forall b
  · exact (Eventually.of_forall b).frequently

variable [Nonempty (Fin m)]

theorem petzThreshold_eq (ha : A.PosDef) (hb : B.PosDef) (r : ℝ) :
    petzThreshold A B r = hoeffding A B r := by
  unfold petzThreshold hoeffding
  refine iSup_congr fun a => iSup_congr fun _ => ?_
  rw [valueAt,ite_eq_right (testing_trace ha hb a).not_ge]

variable (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef)
include hx hy

theorem x168_formula (r : ℝ) :
    x168 X Y r =
      ⨅ s ∈ Icc (0:ℝ) 1, ⨅ t ∈ Icc (0:ℝ) 1, hoeffding (testingArc X s) (testingArc Y t) r := by
  unfold x168
  exact iInf_congr fun s => iInf_congr fun _ => iInf_congr fun t => iInf_congr fun _ =>
    petzThreshold_eq (testingArc_positive hx s) (testingArc_positive hy t) r

theorem x168_upper (o : Bool) (r : ℝ) :
    direct (repeated X) (repeated Y) o r ≤ x168 X Y r := by
  rw [x168_formula hx hy]
  refine le_iInf fun s => le_iInf fun hs => le_iInf fun t => le_iInf fun ht => ?_
  exact testingArc_upper hx hy hs ht o r

theorem x168_attained (r : ℝ) :
    ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1, ∀ o,
      x168 X Y r = pairRate (matTensorPow (testingArc X s)) (matTensorPow (testingArc Y t)) o r := by
  rw [x168_formula hx hy]
  obtain ⟨s,hs,t,ht,h⟩ := testing_minimum (testingArc_continuous hx) (testingArc_continuous hy)
    (testingArc_positive hx) (testingArc_positive hy) r
  refine ⟨s,hs,t,ht,fun o => ?_⟩
  rw [pair_formula (testingArc_positive hx s).posSemidef (testingArc_positive hy t).posSemidef]
  exact h

theorem x168_pair (o : Bool) (r : ℝ) :
    direct (repeated X) (repeated Y) o r = x168 X Y r ↔
      ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1,
        pairRate (matTensorPow (testingArc X s)) (matTensorPow (testingArc Y t)) o r =
          direct (repeated X) (repeated Y) o r := by
  constructor
  · intro e
    obtain ⟨s,hs,t,ht,h⟩ := x168_attained hx hy r
    exact ⟨s,hs,t,ht,(e.trans (h o)).symm⟩
  rintro ⟨s,hs,t,ht,h⟩
  apply le_antisymm (x168_upper hx hy o r)
  rw [← h,x168_formula hx hy,
    pair_formula (testingArc_positive hx s).posSemidef (testingArc_positive hy t).posSemidef]
  exact iInf_le_of_le s (iInf_le_of_le hs (iInf_le_of_le t (iInf_le _ ht)))

theorem x168_radius (o : Bool) (r : ℝ) :
    direct (repeated X) (repeated Y) o r = x168 X Y r ↔
      ∀ d : ℝ, (d:EReal) < x168 X Y r → pathRadius (range X) (range Y) d r < 1 := by
  have test (d : ℝ) : (d:EReal) < direct (repeated X) (repeated Y) o r ↔
      pathRadius (range X) (range Y) d r < 1 := by
    exact testing_path_cut hx hy o d r
  exact ⟨fun h d hd => (test d).mp (hd.trans_eq h.symm),
    fun h => le_antisymm (x168_upper hx hy o r) (cut_le fun d hd => (test d).mpr (h d hd))⟩

theorem x168_strict (o : Bool) (r : ℝ) :
    direct (repeated X) (repeated Y) o r < x168 X Y r ↔
      ∃ d : ℝ, (d:EReal) < x168 X Y r ∧ 1 ≤ pathRadius (range X) (range Y) d r := by
  rw [lt_iff_le_and_ne, and_iff_right (x168_upper hx hy o r),
    Ne, x168_radius hx hy o r]
  push Not
  rfl

theorem x168_commuting
    (cx : ∀ i j, X i * X j = X j * X i) (cy : ∀ i j, Y i * Y j = Y j * Y i)
    (o : Bool) (r : ℝ) :
    direct (repeated X) (repeated Y) o r = x168 X Y r := by
  apply le_antisymm (x168_upper hx hy o r)
  have e : direct (repeated X) (repeated Y) o r = ⨅ i, ⨅ j, hoeffding (X i) (Y j) r :=
    direct_formula X Y (fun i => (hx i).posSemidef) (fun j => (hy j).posSemidef) cx cy o r
  rw [x168_formula hx hy,e]
  refine le_iInf fun i => le_iInf fun j => ?_
  obtain ⟨s,hs,h⟩ := testingArc_endpoint hx i
  obtain ⟨t,ht,k⟩ := testingArc_endpoint hy j
  rw [← h,← k]
  exact iInf_le_of_le s (iInf_le_of_le hs (iInf_le_of_le t (iInf_le _ ht)))

end QuantumSpectral

#print axioms QuantumSpectral.petzThreshold
#print axioms QuantumSpectral.x168
#print axioms QuantumSpectral.x168_petz
#print axioms QuantumSpectral.x168_strict
#print axioms QuantumSpectral.testing_path_cut
#print axioms QuantumSpectral.testingArc_endpoint
#print axioms QuantumSpectral.petzThreshold_eq
#print axioms QuantumSpectral.x168_formula
#print axioms QuantumSpectral.x168_upper
#print axioms QuantumSpectral.x168_attained
#print axioms QuantumSpectral.x168_pair
#print axioms QuantumSpectral.x168_radius
#print axioms QuantumSpectral.x168_commuting
