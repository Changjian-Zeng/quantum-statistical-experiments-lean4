import QuantumDivergenceIdentification.TraceForms

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Set
open Matrix QuantumCommon QCert BlockDiagMemory NestTensor
open JointGrid WordFixed CongruentForms CircleRead ArcOrder RegularBridge WindowBridge PeakForms Real
open SlopeForms SingleSign TargetForms DiskForms ArcForms
set_option maxHeartbeats 2000000

/-- Readings for the rational row samples in the common support sector. -/
def directFamily : Set (Rows → ℝ) :=
  {f | ∃ (L : Type) (_ : Fintype L) (_ : DecidableEq L), Nonempty L ∧
    ∃ (a : L → Fin 2) (s : L → ℝ), RationalRows a s ∧
      (((∀ l, 0 < s l) ∧ ∃ j k : PhaseLabel (Option L), Steps j ∧ Steps k ∧
         (∀ l, 0 < marginal j k l) ∧ f = positiveRead a s j k) ∨
       (∃ b, s b < 0 ∧ (∀ l, l ≠ b → 0 < s l) ∧ ∃ i : PhaseLabel L, Steps i ∧
         (∀ l, l ≠ b → 0 < freq i l) ∧ f = negativeRead a s b i))}

theorem direct_rule {f : Rows → ℝ} (h : f ∈ directFamily) : OrdinaryReading f := by
  obtain ⟨L,fl,dl,n,a,s,_,p⟩ := h
  rcases p with ⟨g,j,k,_,_,hm,rfl⟩ | ⟨b,hb,g,i,_,_,rfl⟩
  · apply positive_read
    exact inv_pos.mpr (Finset.sum_pos (fun l _ => mul_pos (g l) (hm l)) Finset.univ_nonempty)
  · exact negative_read a s b i hb g

theorem direct_ratios (x y : Rows) (m : HasMeet x.val) :
    directValues (chart x) (chart y) x.state y.state = readRatios directFamily x y := by
  ext r
  constructor
  · rintro ⟨_,L,fl,dl,n,a,s,t,p⟩
    rcases p with ⟨g,j,k,hj,hk,hm,e⟩ | ⟨b,hb,g,i,hi,hm,e⟩
    · exact ⟨positiveRead a s j k,⟨L,fl,dl,n,a,s,t,Or.inl ⟨g,j,k,hj,hk,hm,rfl⟩⟩,e⟩
    · exact ⟨negativeRead a s b i,⟨L,fl,dl,n,a,s,t,Or.inr ⟨b,hb,g,i,hi,hm,rfl⟩⟩,e⟩
  · rintro ⟨f,⟨L,fl,dl,n,a,s,t,p⟩,h,e⟩
    refine ⟨(chart x).nonempty m,L,fl,dl,n,a,s,t,?_⟩
    rcases p with ⟨g,j,k,hj,hk,hm,rfl⟩ | ⟨b,hb,g,i,hi,hm,rfl⟩
    · exact Or.inl ⟨g,j,k,hj,hk,hm,h,e⟩
    · exact Or.inr ⟨b,hb,g,i,hi,hm,h,e⟩

end QuantumDivergenceIdentification
