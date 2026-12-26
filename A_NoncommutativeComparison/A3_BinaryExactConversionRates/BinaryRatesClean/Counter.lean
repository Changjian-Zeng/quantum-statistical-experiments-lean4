import States
import Gauge
import Gram

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder ComplexConjugate
namespace QCert

/-- One map must work for both hypotheses. -/
def Converts {I J : Type} [Fintype I] [Fintype J] (a b : Sq I) (c d : Sq J) :=
  ∃ T : Sq I →ₗ[ℂ] Sq J, PTP T ∧ T a = c ∧ T b = d

def Both {I J : Type} [Fintype I] [Fintype J] (a b : Sq I) (c d : Sq J) :=
  Converts a b c d ∧ Converts c d a b

/-- This is the sufficiency direction of (42) restricted to faithful matrices
    of equal dimension nine, on the open interval (1,2). -/
def Sufficiency22 : Prop :=
  ∀ a b c d : Sq I9, State a → State b → State c → State d →
    (∀ α : ℝ, 1 < α → α < 2 →
      0 < (sandTrace a b α).re ∧ 0 < (sandTrace c d α).re ∧
        renyi a b α = renyi c d α) → Both a b c d

theorem equality22 (α : ℝ) :
    0 < (sandTrace XR XS α).re ∧ 0 < (sandTrace YR YS α).re ∧
    sandTrace XR XS α = sandTrace YR YS α ∧ renyi XR XS α = renyi YR YS α := by
  obtain ⟨h1,h2,h3,h4⟩ := labels_valid
  exact ⟨(sandTrace_real h1.1 h2.1 α).1,(sandTrace_real h3.1 h4.1 α).1,
    sandTrace_pair R_valid.1 S_valid.1 α,renyi_pair R_valid.1 S_valid.1 α⟩

theorem refute22 : ¬ Sufficiency22 := by
  intro h
  obtain ⟨h1,h2,h3,h4⟩ := labels_valid
  apply no_positive_map
  refine (h XR XS YR YS h1 h2 h3 h4 ?_).1
  intro α _ _
  obtain ⟨a,b,_,eq⟩ := equality22 α
  exact ⟨a,b,eq⟩

theorem catalyst_no_cancel :
    State XR ∧ State XS ∧ State YR ∧ State YS ∧ State R ∧ State S ∧
    Both (XR ⊗ₖ R) (XS ⊗ₖ S) (YR ⊗ₖ R) (YS ⊗ₖ S) ∧ ¬ Converts XR XS YR YS := by
  obtain ⟨h1,h2,h3,h4⟩ := labels_valid
  exact ⟨h1,h2,h3,h4,R_valid,S_valid,
    ⟨⟨catalyst,catalyst_ptp,catalyst_forward⟩,⟨catalyst,catalyst_ptp,catalyst_backward⟩⟩,
    no_positive_map⟩

end QCert

#print axioms QCert.Converts
#print axioms QCert.Both
#print axioms QCert.Sufficiency22
#print axioms QCert.equality22
#print axioms QCert.refute22
#print axioms QCert.catalyst_no_cancel
