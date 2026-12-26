import QuantumDivergenceIdentification.Classification
import BinaryRatesClean

noncomputable section
namespace QuantumDivergenceIdentification
open Matrix QuantumCommon QCert BlockDiagMemory NestTensor Set WordFixed
open CatalystCenterPetz (asymptoticRateOf)
open scoped MatrixOrder ComplexOrder ENNReal

/-- Finite slopes give the upper bound even when the target rows coincide.
The real infimum is used only after proving that the ratio set is nonempty. -/
theorem ratio_span (x y : Rows) (E : Set ℝ)
    (bound : ∀ q ∈ blockSlopes (plainBlocks x.val y.val), q ∈ lowerBounds E)
    (value : y.val 0 ≠ y.val 1 → E.Nonempty ∧
      asymptoticRateOf (plainBlocks x.val y.val) = ENNReal.ofReal (sInf E)) :
    NestOrder.span R (place x) (place y) = sInf (ENNReal.ofReal '' E) := by
  have st := plain_stable x.val y.val (fun i => (x.state i).2) (fun i => (y.state i).2)
  have zero : (0:ℝ) ∈ lowerBounds E :=
    bound 0 ⟨1,0,one_pos,st.empty 1,by simp⟩
  refine (NestTensor.physical x.state y.state).symm.trans ?_
  apply PinnedRates.pin_value_eq
  · rw [rate_eq_blocks st]
    refine sSup_le ?_
    rintro _ ⟨q,hq,rfl⟩
    refine le_sInf ?_
    rintro _ ⟨r,hr,rfl⟩
    exact ENNReal.ofReal_le_ofReal (bound q hq hr)
  intro r hr
  by_cases h : y.val 0 = y.val 1
  · rw [(ArcRates.free_rate x.state y.state (Or.inr h)).2]
    exact le_top
  obtain ⟨ne,e⟩ := value h
  rw [e]
  exact ENNReal.ofReal_le_ofReal (le_csInf ne fun q hq =>
    (ENNReal.ofReal_le_ofReal_iff (zero hq)).mp (hr.trans (sInf_le ⟨q,hq,rfl⟩)))

theorem shape_square {p : Profile} (sh : shape p = .N) :
    ¬ p.2.2.2.1 ∧ p.2.2.2.2 := by
  unfold shape at sh
  split_ifs at sh
  simp_all

theorem shape_joint {p : Profile} (sh : shape p = .J) :
    ¬ p.2.1 ∧ ¬ p.2.2.1 ∧ p.2.2.2.1 := by
  unfold shape at sh
  split_ifs at sh
  simp_all

theorem square_span (x y : Rows) (sh : shape (profile x) = .N) (mem : profile x ≤ profile y) :
    NestOrder.span R (place x) (place y) =
      sInf (ENNReal.ofReal '' SlopeForms.squareValues x.val y.val) := by
  have tests := (profile_moves x y).mpr mem
  have no : ¬ HasMeet x.val := (shape_square sh).1
  have nx : x.val 0 * x.val 1 ≠ 0 := (shape_square sh).2
  have ny := tests.2.2.1 nx
  apply ratio_span
  · exact fun _ h => SlopeForms.square_lower
      (SlopeForms.square_necessary x.state y.state nx ny h)
  intro ne
  refine ⟨ArcOrder.square_nonempty x.val y.state ny ne,?_⟩
  rw [PinnedRates.pin_square_rate x.state y.state no,PinnedRates.squareValue,
    ite_eq_right (not_or.mpr ⟨nx,ne⟩),ite_eq_left tests]

theorem joint_span (x y : Rows) (sh : shape (profile x) = .J) (mem : profile x ≤ profile y)
    (u : Charts x.val) (v : Charts y.val) :
    NestOrder.span R (place x) (place y) =
      sInf (ENNReal.ofReal '' ArcOrder.allRatios u v x.state y.state) := by
  have tests := (profile_moves x y).mpr mem
  obtain ⟨left,right,meet⟩ := shape_joint sh
  have nx : x.val 0 * x.val 1 ≠ 0 := ArcRates.meet_overlap x.state meet
  have ny := tests.2.2.1 nx
  have hm := tests.2.2.2 meet
  apply ratio_span
  · intro q h
    have nn : 0 ≤ q := by
      obtain ⟨n,m,_,_,rfl⟩ := h
      positivity
    exact (ArcOrder.ratio_criterion x.state y.state nx ny hm u v nn).mp
      (ArcOrder.block_phase x.state y.state nx ny hm q h)
  intro ne
  refine ⟨(ArcOrder.square_nonempty x.val y.state ny ne).mono subset_union_left,?_⟩
  rw [ArcRates.pair_rate x.state y.state left right u v,ArcRates.pairValue,
    ite_eq_right (not_or.mpr ⟨nx,ne⟩),ArcRates.finiteValue,ite_eq_left tests]

end QuantumDivergenceIdentification
