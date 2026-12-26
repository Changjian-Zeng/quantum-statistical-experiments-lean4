import PinOrdLimitUniversal
import TracePositive

noncomputable section
namespace PinOrd
open Matrix QuantumCommon QCert MeasureTheory Topology Filter Set
open scoped Matrix.Norms.Frobenius ComplexConjugate
set_option maxHeartbeats 1800000

open scoped MatrixOrder ComplexOrder
open ArcOrder
variable {I : Type} [Fintype I] [DecidableEq I]
    {P Q A : Sq I} {d f : I → ℝ}

structure Projector (P : Sq I) : Prop where
  hermitian : P.IsHermitian
  square : P*P=P

omit [DecidableEq I] in
theorem Projector.pos (h : Projector P) : P.PosSemidef := by
  have k := posSemidef_self_mul_conjTranspose P
  rwa [h.hermitian.eq,h.square] at k

theorem Projector.bound (h : Projector P) : P ≤ 1 := by
  have k := posSemidef_self_mul_conjTranspose (1-P)
  rw [conjTranspose_sub,conjTranspose_one,h.hermitian.eq,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one,h.square,sub_self,sub_zero] at k
  exact Matrix.le_iff.mpr k

omit [DecidableEq I] in
theorem Projector.product (h : Projector P) (k : Projector Q) (e : Commute P Q) :
    Projector (P*Q) := by
  constructor
  · rw [Matrix.IsHermitian,conjTranspose_mul,k.hermitian.eq,h.hermitian.eq,e.eq]
  · rw [← Matrix.mul_assoc,Matrix.mul_assoc P Q,e.symm.eq,← Matrix.mul_assoc,h.square,
      Matrix.mul_assoc,k.square]

theorem Projector.trace_bound (h : Projector P) (a : A.PosSemidef) :
    (A*P).trace.re ≤ A.trace.re := by
  simpa only [Matrix.mul_one] using mul_trace_mono a h.bound

theorem trace_order {B : Sq I} (h : A ≤ B) : A.trace.re ≤ B.trace.re := by
  simpa only [Matrix.one_mul] using mul_trace_mono Matrix.PosSemidef.one h

def spectral (U : Rot I) (d : I → ℝ) : Sq I :=
  U.val * Matrix.diagonal (fun i => (d i:ℂ)) * U.valᴴ

theorem spectral_mul (U : Rot I) (d f : I → ℝ) :
    spectral U d * spectral U f = spectral U (fun i => d i * f i) := by
  unfold spectral
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ U.valᴴ,rot_iso,
    Matrix.mul_one,Matrix.mul_assoc U.val (Matrix.diagonal _),diagonal_mul_diagonal]
  simp only [Complex.ofReal_mul]

theorem spectral_add (U : Rot I) (d f : I → ℝ) :
    spectral U d + spectral U f = spectral U (fun i => d i + f i) := by
  unfold spectral
  rw [← Matrix.add_mul,← Matrix.mul_add,diagonal_add]
  simp only [Complex.ofReal_add]

theorem spectral_scale (U : Rot I) (d : I → ℝ) (r : ℝ) :
    r • spectral U d = spectral U (fun i => r * d i) := by
  unfold spectral
  rw [← Matrix.smul_mul,← Matrix.mul_smul,← Matrix.diagonal_smul]
  simp only [Complex.ofReal_mul,Pi.smul_def,Complex.real_smul]

theorem spectral_one (U : Rot I) : spectral U (fun _ => 1) = 1 := by
  simp only [spectral,Complex.ofReal_one,diagonal_one,Matrix.mul_one,rot_coiso]

theorem spectral_hermitian (U : Rot I) (d : I → ℝ) : (spectral U d).IsHermitian := by
  simp only [Matrix.IsHermitian,spectral,conjTranspose_mul,conjTranspose_conjTranspose,
    diagonal_conjTranspose,Pi.star_def,Complex.star_def,Complex.conj_ofReal,Matrix.mul_assoc]

theorem spectral_mono (U : Rot I) (h : ∀ i, d i ≤ f i) :
    spectral U d ≤ spectral U f := by
  apply Matrix.le_iff.mpr
  unfold spectral
  rw [← Matrix.sub_mul,← Matrix.mul_sub,diagonal_sub]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.diagonal
  exact fun i => sub_nonneg.mpr (Complex.le_def.mpr ⟨h i,rfl⟩)

theorem spectral_trace (U : Rot I) (d : I → ℝ) :
    (spectral U d).trace.re = ∑ i, d i := by
  rw [spectral,Matrix.trace_mul_cycle,rot_iso,Matrix.one_mul,Matrix.trace_diagonal]
  simp only [Complex.re_sum,Complex.ofReal_re]

theorem spectral_commute {U : Rot I} (g : ℝ → ℝ) (h : Commute A (spectral U d)) :
    Commute A (spectral U (fun i => g (d i))) := by
  let D (x : I → ℝ) := Matrix.diagonal fun i => (x i:ℂ)
  have k := congrArg (fun M : Sq I => U.valᴴ * M * U.val) h.eq
  dsimp only [spectral] at k
  simp only [Matrix.mul_assoc,rot_iso,Matrix.mul_one] at k
  rw [← Matrix.mul_assoc U.valᴴ U.val,rot_iso,Matrix.one_mul] at k
  have b : (U.valᴴ * (A * U.val)) * D d = D d * (U.valᴴ * (A * U.val)) := by
    simpa only [D,Matrix.mul_assoc] using k
  have a : (U.valᴴ * (A * U.val)) * D (fun i => g (d i)) =
      D (fun i => g (d i)) * (U.valᴴ * (A * U.val)) := by
    ext i j : 1
    have e := congrArg (fun M : Sq I => M i j) b
    dsimp only [D] at e ⊢
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal] at e ⊢
    rw [mul_comm _ (↑(d j):ℂ)] at e
    by_cases z : (U.valᴴ * (A * U.val)) i j = 0
    · rw [z,mul_zero,zero_mul]
    · rw [Complex.ofReal_injective (mul_right_cancel₀ z e),mul_comm]
  have c := congrArg (fun M : Sq I => U.val * M * U.valᴴ) a
  dsimp only [D] at c
  simp only [Matrix.mul_assoc] at c
  rw [← Matrix.mul_assoc U.val U.valᴴ,rot_coiso,Matrix.one_mul,Matrix.mul_one] at c
  unfold Commute SemiconjBy spectral
  simpa only [Matrix.mul_assoc] using c

end PinOrd
#print axioms PinOrd.Projector
#print axioms PinOrd.Projector.pos
#print axioms PinOrd.Projector.bound
#print axioms PinOrd.Projector.product
#print axioms PinOrd.Projector.trace_bound
#print axioms PinOrd.trace_order
#print axioms PinOrd.spectral
#print axioms PinOrd.spectral_mul
#print axioms PinOrd.spectral_add
#print axioms PinOrd.spectral_scale
#print axioms PinOrd.spectral_one
#print axioms PinOrd.spectral_hermitian
#print axioms PinOrd.spectral_mono
#print axioms PinOrd.spectral_trace
#print axioms PinOrd.spectral_commute
