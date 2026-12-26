import BlockSupply

noncomputable section
namespace WordFixed
open Matrix QuantumCommon QCert BlockDiagMemory WindowBridge RegularBridge Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2400000

variable {D O F U E L : Type} [Fintype D] [DecidableEq D] [Fintype O] [DecidableEq O]
    [Fintype F] [DecidableEq F] [Fintype U] [DecidableEq U] [Fintype E] [Fintype L]
    {W : E → Matrix D F ℂ} {V : L → Matrix O U ℂ}

def direct_map (c : LeftData W) (Γ : CPTPMap D O) (t : LeftData V) : CPTPMap F U :=
  (columnShrink V t.hp).comp (Γ.comp (kraus_channel W c.gram))

theorem target_moment [Nonempty U] (c : LeftData W) (Γ : CPTPMap D O) (t : LeftData V)
    {Y : Sq O} {B : Sq U} {s : ℝ} (hs : -1 < s) (hu : s < 1) (ne : s ≠ 0)
    (act : ∀ j, V j * B = weightedForm (colMass V) s Y * V j) (z : F → ℂ) :
    let T := (kraus_channel W c.gram).apply (vecMulVec z (star z))
    ∃ (Q : O → Sq O) (a : O → ℝ), ProjectionFamily Q ∧ (∀ i, (Q i).trace.re = 1) ∧
      (∀ i, 0 ≤ a i) ∧ binEval Q a = Y * Γ.apply T * Yᴴ ∧
      Signed s ((Fintype.card U:ℝ)^(-s) *
        (star z ⬝ᵥ (meanDualApply (direct_map c Γ t) B *ᵥ z)).re) (traceSize Q a s) := by
  intro T
  have tp : T.PosSemidef := (kraus_channel W c.gram).apply_posSemidef (pure_pos z)
  obtain ⟨Q,a,qp,qt,ha,eq⟩ := unit_spectrum ((Γ.apply_posSemidef tp).mul_mul_conjTranspose_same Y)
  obtain ⟨M,m,mp,hm,em⟩ := mass_spectrum t.hp
  have tot : (binEval M m).trace.re = Fintype.card U := em ▸ column_trace t.gram
  have hc : (weightedForm (colMass V) s Y)ᴴ = weightedForm (colMass V) s Y := by
    rw [weightedForm,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      mass_herm t.hp,Matrix.mul_assoc]
  have mem : weightedForm (colMass V) s Y ∈ leftSpace V := ⟨B,act⟩
  have comm := left_commute t.gram mem (by rw [hc]; exact mem)
  have read := shrink_read t.gram t.hp act comm
  refine ⟨Q,a,qp,qt,ha,eq,?_⟩
  have bound := weighted_trace qp mp hm ha (by positivity : 0 < (Fintype.card U:ℝ)) tot hs hu ne
  rw [trace_read,direct_map,CPTPMap.comp_apply,CPTPMap.comp_apply,← mean_dual_pairing,
    read,weightedForm,← em,mass_power mp hm,← trace_conjugate]
  rw [eq] at bound
  exact bound

end WordFixed
#print axioms WordFixed.direct_map
#print axioms WordFixed.target_moment
