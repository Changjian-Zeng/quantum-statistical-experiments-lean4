import PinDiffFailure
import RayProduct

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open AnchorRates Real Filter
open JointGrid (OpenPowers Packet Full blockChart)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 2000000

variable {L : Type} {w : L → ℝ} {X Y : Packet (Option L)}
    {n : ℕ} {s r t : ℝ}


open JointLift JointGrid
variable {I O E : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype E] {A B a b : ℝ} {T H : Sq I} {K : E → Matrix O I ℂ}

theorem diff_tensor_scale (a : ℝ) (A : Sq I) (n : ℕ) :
    tensorPowerMat (a • A) n = a^n • tensorPowerMat A n := by
  ext x y : 1
  simp only [tensorPowerMat_apply,Matrix.smul_apply,Complex.real_smul,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Complex.ofReal_pow]

theorem diff_tensor_le (ht : T.PosSemidef) (h : T ≤ H) (n : ℕ) :
    tensorPowerMat T n ≤ tensorPowerMat H n := by
  induction n with
  | zero => rw [tensor_zero,tensor_zero]
  | succ n ih =>
    rw [split_tensor,split_tensor,Matrix.le_iff]
    exact (Matrix.le_iff.mp (RayForms.tensor_order ht (tensorPowerMat_posSemidef ht n) h ih)).submatrix _

theorem diff_tensor_upper (ht : T.PosSemidef) (h : T ≤ exp t • (1:Sq I)) (n : ℕ) :
    tensorPowerMat T n ≤ exp (t*n) • (1:Sq (Fin n → I)) := by
  have l := diff_tensor_le ht h n
  rwa [diff_tensor_scale,diff_one,← exp_nat_mul,mul_comm] at l

theorem diff_inverse {R : Sq I} (hr : R * H = 1)
    (u : Rᴴ * R ≤ exp t • (1:Sq I)) (l : Hᴴ * H ≤ exp t • (1:Sq I)) (n : ℕ) :
    let S := tensorPowerMat R n
    S * tensorPowerMat H n = 1 ∧ exp (-(t*n)) • (1:Sq (Fin n → I)) ≤ Sᴴ * S ∧
      Sᴴ * S ≤ exp (t*n) • (1:Sq (Fin n → I)) := by
  let S := tensorPowerMat R n
  let P := tensorPowerMat H n
  have e : S * P = 1 := by rw [show S = _ from rfl,show P = _ from rfl,tensorPowerMat_mul,hr,diff_one]
  have f : P * S = 1 := mul_eq_one_comm.mp e
  have a : Pᴴ * P ≤ exp (t*n) • (1:Sq (Fin n → I)) := by
    rw [show P = _ from rfl,tensorPowerMat_conjTranspose,tensorPowerMat_mul]
    exact diff_tensor_upper (Matrix.posSemidef_conjTranspose_mul_self _) l n
  have b := (Matrix.le_iff.mp a).conjTranspose_mul_mul_same S
  rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.le_iff,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,← Matrix.mul_assoc Sᴴ Pᴴ P,← conjTranspose_mul,f,conjTranspose_one,
    Matrix.one_mul,f] at b
  refine ⟨e,?_,?_⟩
  · have c := smul_le_smul_of_nonneg_left b (inv_pos.mpr (exp_pos (t*n))).le
    rwa [inv_smul_smul₀ (exp_pos _).ne',← exp_neg] at c
  · rw [tensorPowerMat_conjTranspose,tensorPowerMat_mul]
    exact diff_tensor_upper (Matrix.posSemidef_conjTranspose_mul_self _) u n

theorem diff_spectrum [Finite L] (Y : Packet (Option L)) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ n : ℕ, (Fintype.card (Fin n → Y.D) : ℝ) ≤ exp (d*n) ∧
      ∀ i, ∃ R : Sq (Fin n → Y.D), R * tensorPowerMat (Y.val (some i)) n = 1 ∧
        exp (-(d*n)) • (1:Sq (Fin n → Y.D)) ≤ Rᴴ * R ∧
        Rᴴ * R ≤ exp (d*n) • (1:Sq (Fin n → Y.D)) := by
  have f (U : Sq Y.D) : ∀ᶠ d : ℝ in atTop, Uᴴ * U ≤ exp d • (1:Sq Y.D) := by
    filter_upwards [eventually_ge_atTop (Uᴴ*U).trace.re] with d h
    exact (diff_upper (Matrix.posSemidef_conjTranspose_mul_self U)).trans
      (diff_id_le (h.trans (by linarith [Real.add_one_le_exp d])))
  have g (i : L) := (f (Y.val (some i))⁻¹).and (f (Y.val (some i)))
  obtain ⟨d,p,b⟩ := ((eventually_ge_atTop (Fintype.card Y.D : ℝ)).and
    (eventually_all.mpr g)).exists
  refine ⟨d,(Nat.cast_nonneg _).trans p,fun n => ⟨?_,fun i => ?_⟩⟩
  · rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,mul_comm,exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (p.trans (by linarith [Real.add_one_le_exp d])) n
  · have eq : (Y.val (some i))⁻¹ * Y.val (some i) = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (Y.hp _).isUnit)
    exact ⟨_,diff_inverse eq (b i).1 (b i).2 n⟩

end PinnedRates
#print axioms PinnedRates.diff_tensor_scale
#print axioms PinnedRates.diff_tensor_le
#print axioms PinnedRates.diff_tensor_upper
#print axioms PinnedRates.diff_inverse
#print axioms PinnedRates.diff_spectrum