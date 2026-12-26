import CornerMap
import CenterPower
import ComposedRead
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

def colMass {I : Type} [Fintype I] (V : E → Matrix I F ℂ) : Sq I := ∑ j, V j * (V j)ᴴ

structure LeftData {I : Type} [Fintype I] [DecidableEq I] (V : E → Matrix I F ℂ) : Prop where
  gram : ∑ j, (V j)ᴴ * V j = 1
  hp : (colMass V).PosDef
  image : ∀ A : Sq F, (∑ j, V j * A * (V j)ᴴ) ∈ leftSpace V

theorem left_input {H : Sq (D × J)}
    (c : LeftData W) (hh : H.PosSemidef) (hm : H ∈ leftSpace W) (s : ℝ) :
    ∃ (A : (D × J) → Sq (D × J)) (a : D × J → ℝ),
      ProjectionFamily A ∧ (∀ i, (A i).trace.re = 1) ∧ (∀ i, 0 ≤ a i) ∧
      binEval A a = H ∧ RegularInput A a s (massPower (colMass W) s * H).trace.re := by
  have comm := left_commute c.gram hm (by rw [hh.isHermitian.eq]; exact hm)
  obtain ⟨A,m,a,ap,at',mp,ha,em,ea⟩ := joint_spectrum c.hp hh comm
  refine ⟨A,a,ap,at',ha,ea,?_⟩
  have mem : binEval A m ∈ leftSpace W := by
    rw [em]
    simpa only [colMass,Matrix.mul_one] using c.image 1
  have fac := algebra_eval ap (left_one W) left_mul mem (fun t => t^(s-1))
  have eq := left_mul fac (show binEval A a ∈ leftSpace W from ea.symm ▸ hm)
  rw [spectral_mul ap] at eq
  obtain ⟨T,ht⟩ := eq
  have pos : (binEval A (fun i => (m i)^(s-1)*a i)).PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ =>
      (atAngle_proj_pos (ap.herm i) (ap.idem i)).smul
        (mul_nonneg (rpow_nonneg (mp i).le _) (ha i))
  have tp : T.PosSemidef := by
    rw [← left_unique c.gram ht]
    exact Matrix.posSemidef_sum _ (fun _ _ => pos.conjTranspose_mul_mul_same _)
  refine ⟨F,E,inferInstance,inferInstance,inferInstance,W,T,m,tp,mp,c.gram,em.symm,ht,?_⟩
  rw [← em,← ea,mass_power ap mp,spectral_mul ap]

def weightedForm {I : Type} [Fintype I] [DecidableEq I] (M : Sq I) (s : ℝ) (Z : Sq I) : Sq I :=
  Zᴴ * massPower M s * Z

theorem read_source (c : LeftData W) {Z : Sq (D × J)} (e : Z ∈ leftSpace W)
    (f : Zᴴ ∈ leftSpace W) (s : ℝ) (z : F → ℂ) :
    let R := kraus_channel W c.gram
    let H := Z * R.apply (vecMulVec z (star z)) * Zᴴ
    ∃ (A : (D × J) → Sq (D × J)) (a : D × J → ℝ),
      ProjectionFamily A ∧ (∀ i, (A i).trace.re = 1) ∧ (∀ i, 0 ≤ a i) ∧
      binEval A a = H ∧
      RegularInput A a s (star z ⬝ᵥ meanDualApply R (weightedForm (colMass W) s Z) *ᵥ z).re := by
  intro R H
  have mem : R.apply (vecMulVec z (star z)) ∈ leftSpace W := by
    rw [show R = kraus_channel W c.gram from rfl,kraus_channel_apply]
    exact c.image _
  have hm : H ∈ leftSpace W := left_mul (left_mul e mem) f
  have hp := (R.apply_posSemidef (pure_pos z)).mul_mul_conjTranspose_same Z
  rw [trace_read,weightedForm,← trace_conjugate]
  exact left_input c hp hm s

end RegularBridge
#print axioms RegularBridge.colMass
#print axioms RegularBridge.LeftData
#print axioms RegularBridge.left_input
#print axioms RegularBridge.weightedForm
#print axioms RegularBridge.read_source
