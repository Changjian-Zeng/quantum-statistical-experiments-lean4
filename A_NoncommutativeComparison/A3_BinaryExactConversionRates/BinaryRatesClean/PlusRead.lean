import PlusBase
import OrdinaryLaw
import RemainderGram

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge JointGrid JointLift WindowBridge SingleSign
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 450000

variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ} {f : Packet L → ℝ}

theorem plus_scalar_inv (D : Type) [Fintype D] [DecidableEq D] (x : ℝ) :
    CFC.sqrt ((exp x • (1:Sq D))⁻¹) = exp (-x/2) • (1:Sq D) := by
  have e : (exp x • (1:Sq D))⁻¹ = (exp (-x/2) • (1:Sq D))^2 := by
    apply Matrix.inv_eq_right_inv
    rw [sq,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.one_mul,
      smul_smul,smul_smul,← exp_add,← exp_add,show x + -x/2 + -x/2 = 0 by ring,exp_zero,one_smul]
  have hp : (exp (-x/2) • (1:Sq D)).PosDef := Matrix.PosDef.one.smul (exp_pos _)
  rw [e,CFC.sqrt_sq _ hp.posSemidef.nonneg]

theorem plus_scalar_packet (hw : OpenPowers w) (x : L → ℝ) :
    plusFactors (scalarInput x) = lineTest w (fun i => x i / w i) := by
  unfold plusFactors scalarInput packetOf lineTest shiftBy Packet.one
  congr 1
  funext i
  change CFC.sqrt ((exp (x i) • (1:Sq Unit))⁻¹) =
    exp (-w i * (x i / w i) / 2) • (1:Sq Unit)
  rw [plus_scalar_inv,neg_mul,mul_div_cancel₀ _ (hw i).2.2]

theorem plus_scalar [Fintype L] [DecidableEq L] (hw : OpenPowers w) (r : Reading w f)
    (x : L → ℝ) :
    f (plusFactors (scalarInput x)) = exp (∑ i, x i * posCoeff w (coeff w f) i) := by
  rw [plus_scalar_packet hw,line_formula hw r]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp only [posCoeff]; ring

theorem plus_mono (hw : OpenPowers w) (r : Reading w f) (hs : ∀ i, 0 < w i)
    {X Y : L → Sq D} (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef)
    (le : ∀ i, X i ≤ Y i) :
    f (plusFactors (packetOf X hx)) ≤ f (plusFactors (packetOf Y hy)) := by
  apply r.mono
  change Across w (fun i => CFC.sqrt ((X i)⁻¹)) (fun i => CFC.sqrt ((Y i)⁻¹))
  refine ⟨CPTPMap.id D,fun i => (test_iff (hw i).2.1).mpr ?_⟩
  intro I fi di T ht
  rw [amp_id]
  have cmp : (CFC.sqrt (Y i)⁻¹)ᴴ * CFC.sqrt (Y i)⁻¹ ≤
      (CFC.sqrt (X i)⁻¹)ᴴ * CFC.sqrt (X i)⁻¹ := by
    rw [form_root_gram (hy i).inv,form_root_gram (hx i).inv]
    exact form_inv_le (hx i) (hy i) (le i)
  exact ⟨fun _ => statistic_le_gram cmp (hw i).2.1 ht,
    fun hn => ((hs i).not_ge hn.le).elim⟩

end CongruentForms
#print axioms CongruentForms.plus_scalar_inv
#print axioms CongruentForms.plus_scalar_packet
#print axioms CongruentForms.plus_scalar
#print axioms CongruentForms.plus_mono
