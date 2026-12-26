import QuantumDivergenceIdentification.TraceForms

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Set
open scoped ENNReal
open Matrix QuantumCommon QCert BlockDiagMemory NestTensor
open scoped Kronecker MatrixOrder ComplexOrder
open JointGrid WordFixed CongruentForms CircleRead ArcOrder RegularBridge WindowBridge PeakForms Real
open SlopeForms SingleSign TargetForms DiskForms ArcForms
set_option maxHeartbeats 2000000

/-- Lower readings for inclusion of the first support in the second. -/
def fixedFamily : Set (Rows → ℝ) :=
  {f | ∃ (L : Type) (_ : Fintype L) (_ : DecidableEq L)
    (a : L → Fin 2) (s : L → ℝ), (∀ l, a l = 0 → s l = 1) ∧
    (∀ l, a l = 1 → s l < 1) ∧
    (((∀ l, 0 < s l) ∧ (∀ l, s l ≤ 1) ∧ ∃ j k : PhaseLabel (Option L),
      0 < tableOrder s j k ∧ f = positiveRead a s j k) ∨
    (∃ b : L, s b < 0 ∧ -1 < s b ∧ (∀ l, l ≠ b → 0 < s l) ∧
      (∀ l, l ≠ b → s l ≤ 1) ∧ ∃ i : PhaseLabel L, f = negativeRead a s b i))}

theorem fixed_rule {f : Rows → ℝ} (h : f ∈ fixedFamily) : OrdinaryReading f := by
  obtain ⟨L,fl,dl,a,s,_,_,e⟩ := h
  rcases e with ⟨_,_,j,k,q,rfl⟩ | ⟨b,hb,_,p,_,i,rfl⟩
  · exact positive_read a s j k q
  · exact negative_read a s b i hb p

theorem fixed_ratios (x y : Rows) (m : HasMeet x.val) :
    fixedValues (chart x) (chart y) x.state y.state = readRatios fixedFamily x y := by
  ext r
  constructor
  · rintro ⟨_,L,fl,dl,a,s,u,v,e⟩
    rcases e with ⟨p,t,j,k,q,h⟩ | ⟨b,hb,z,p,t,i,h⟩
    · exact ⟨positiveRead a s j k,⟨L,fl,dl,a,s,u,v,Or.inl ⟨p,t,j,k,q,rfl⟩⟩,h⟩
    · refine ⟨negativeRead a s b i,⟨L,fl,dl,a,s,u,v,Or.inr ⟨b,hb,z,p,t,i,rfl⟩⟩,?_⟩
      simpa only [negativeRead,single_table_trace,traceRatio] using h
  · rintro ⟨f,⟨L,fl,dl,a,s,u,v,e⟩,h⟩
    refine ⟨(chart x).nonempty m,L,fl,dl,a,s,u,v,?_⟩
    rcases e with ⟨p,t,j,k,q,rfl⟩ | ⟨b,hb,z,p,t,i,rfl⟩
    · exact Or.inl ⟨p,t,j,k,q,h⟩
    · refine Or.inr ⟨b,hb,z,p,t,i,?_⟩
      simpa only [negativeRead,single_table_trace,traceRatio] using h

end QuantumDivergenceIdentification
