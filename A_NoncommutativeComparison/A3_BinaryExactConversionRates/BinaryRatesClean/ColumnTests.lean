import GridSample
import LeftRead
import ColumnRead
noncomputable section
namespace RegularBridge
open WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 3000000

variable {D J O F U E L : Type} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]
    [Fintype O] [DecidableEq O] [Fintype F] [DecidableEq F] [Fintype U] [DecidableEq U]
    [Fintype E] [Fintype L] {W : E → Matrix (D × J) F ℂ} {V : L → Matrix O U ℂ}
    {s g : ℝ} {N : ℕ} {Γ : CPTPMap D O} {X : Sq D} {Y : Sq O}

def wired (c : LeftData W) (Γ : CPTPMap D O) (t : LeftData V) : CPTPMap F U :=
  compressed (kraus_channel W c.gram) Γ (columnShrink V t.hp)

def ColumnTest (W : E → Matrix (D × J) F ℂ) (V : L → Matrix O U ℂ) (X : Sq D) (Y : Sq O)
    (N : ℕ) (g s : ℝ) (A : Sq F) (B : Sq U) : Prop :=
  ∃ (S : J → Sq J) (d : J → ℝ), ProjectionFamily S ∧ (∀ j, (S j).trace.re = 1) ∧
    LabelFamily d g s N ∧
    let Z := X ⊗ₖ binEval S (fun i => d i ^ (-s/2))
    Z ∈ leftSpace W ∧ Zᴴ ∈ leftSpace W ∧
    (∀ j, W j * A = weightedForm (colMass W) s Z * W j) ∧
    (∀ j, V j * B = weightedForm (colMass V) s Y * V j)

theorem test_of_columns {A : Sq F} {B : Sq U} (c : LeftData W) (t : LeftData V)
    (hs : -1 ≤ s) (ne : s ≠ 0) (test : ColumnTest W V X Y N g s A B) :
    Tests Γ X Y N g s (Fintype.card U) A (meanDualApply (wired c Γ t) B) := by
  obtain ⟨S,d,p,st,ld,data⟩ := test
  let Z := X ⊗ₖ binEval S (fun i => d i ^ (-s/2))
  obtain ⟨z1,z2,src,tgt⟩ := data
  have hd := (label_power hs ne ld).1
  obtain ⟨M,m,q,hm,em⟩ := mass_spectrum t.hp
  have tot : (binEval M m).trace.re = Fintype.card U := em ▸ column_trace t.gram
  have hc : (weightedForm (colMass V) s Y)ᴴ = weightedForm (colMass V) s Y := by
    rw [weightedForm,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      mass_herm t.hp,Matrix.mul_assoc]
  have act : weightedForm (colMass V) s Y ∈ leftSpace V := ⟨B,tgt⟩
  have comm := left_commute t.gram act (by rw [hc]; exact act)
  have read := shrink_read t.gram t.hp tgt comm
  refine ⟨J,inferInstance,inferInstance,S,d,M,m,p,st,ld,q,hm,tot,?_⟩
  intro z
  let R := kraus_channel W c.gram
  let T := R.apply (vecMulVec z (star z))
  let Φ := partialChannel D J
  have tp := Φ.apply_posSemidef (R.apply_posSemidef (pure_pos z))
  obtain ⟨P,a,pp,pt,pa,eq,reg⟩ := read_source c z1 z2 s z
  rw [recover_read c.gram src] at reg
  refine ⟨Φ.apply T,P,a,tp,pp,pt,pa,reg,?_,?_⟩
  · rw [eq,show Φ = partialChannel D J from rfl,partial_apply]
    exact (sandwich_partial p hd s X T).symm
  · rw [wired,compose_read,read,weightedForm,← em,mass_power q hm,← trace_conjugate]

end RegularBridge
#print axioms RegularBridge.wired
#print axioms RegularBridge.ColumnTest
#print axioms RegularBridge.test_of_columns
