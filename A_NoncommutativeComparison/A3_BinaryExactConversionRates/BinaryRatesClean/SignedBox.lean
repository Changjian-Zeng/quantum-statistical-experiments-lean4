import SignedFloor
import RayBase

noncomputable section
namespace RayForms
open JointGrid CongruentForms Matrix QCert QuantumCommon BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {L D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

theorem signed_sym_lower {A : Sq D} {x : ℝ} (hx : 0 ≤ x)
    (lo : x • (1:Sq D) ≤ A) (n : ℕ) : x^n • (1:Sq ↥(typeSet D n)) ≤ symAct A n := by
  have l := symAct_mono (Matrix.PosSemidef.one.smul hx) lo n
  rwa [symAct_smul,symAct_one] at l

theorem signed_tensor_upper {B : Sq E} {y : ℝ} (hp : B.PosSemidef)
    (hi : B ≤ y • (1:Sq E)) (n : ℕ) : tensorPowerMat B n ≤ y^n • (1:Sq (Fin n → E)) := by
  have le := Matrix.le_iff.mpr (indexOrder_tensor_mono hp (Matrix.le_iff.mp hi) n)
  have eq : tensorPowerMat (y • (1:Sq E)) n = y^n • tensorPowerMat (1:Sq E) n := by
    ext u v : 1
    simp only [tensorPowerMat_apply,Matrix.smul_apply,Complex.real_smul,
      Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Complex.ofReal_pow]
  rwa [eq,tensorPowerMat_one] at le

variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}

theorem weighted_floor (h : Ordinary c g) {A : L → Sq D} {B : L → Sq E}
    {U : Matrix E D ℂ} {x y b : ℝ} {s : L → ℝ}
    (hx : 0 < x) (hy : 0 < y) (hb : 0 < b)
    (lo : ∀ i, x • (1:Sq D) ≤ A i) (hi : ∀ i, B i ≤ y • (1:Sq E))
    (least : ∀ r : ℝ, Uᴴ*U ≤ r • (1:Sq D) → b ≤ r)
    (hs : ∀ i, 0 ≤ s i) (le : ∀ i, U*A i*Uᴴ ≤ s i • B i) :
    (x/y)*b ≤ weightFactor c s := by
  have pos := mul_pos (div_pos hx hy) hb
  refine (weight_const h.degree pos).symm.trans_le ?_
  apply Finset.prod_le_prod₀
  · exact fun _ _ => rpow_nonneg pos.le _
  · intro i _
    exact rpow_le_rpow pos.le (signed_floor hx hy (lo i) (hi i) least (hs i) (le i))
      ((degree_parts h.nonneg h.degree).1 i)

theorem weighted_power_floor (h : Ordinary c g) {A : L → Sq D} {B : L → Sq E}
    {n : ℕ} {U : Matrix (Fin n → E) ↥(typeSet D n) ℂ} {x y b : ℝ} {s : L → ℝ}
    (hx : 0 < x) (hy : 0 < y) (hb : 0 < b) (hp : ∀ i, (B i).PosSemidef)
    (lo : ∀ i, x • (1:Sq D) ≤ A i) (hi : ∀ i, B i ≤ y • (1:Sq E))
    (least : ∀ r : ℝ, Uᴴ*U ≤ r • (1:Sq ↥(typeSet D n)) → b ≤ r)
    (hs : ∀ i, 0 ≤ s i)
    (le : ∀ i, U*symAct (A i) n*Uᴴ ≤ s i • tensorPowerMat (B i) n) :
    (x/y)^n*b ≤ weightFactor c s := by
  rw [div_pow]
  exact weighted_floor h (pow_pos hx n) (pow_pos hy n) hb
    (fun i => signed_sym_lower hx.le (lo i) n)
    (fun i => signed_tensor_upper (hp i) (hi i) n) least hs le

end RayForms
#print axioms RayForms.signed_sym_lower
#print axioms RayForms.signed_tensor_upper
#print axioms RayForms.weighted_floor
#print axioms RayForms.weighted_power_floor
