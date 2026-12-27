import CatOrder
import AnchorCoherenceObstruction

namespace CatalyticStructure
open Matrix QuantumCommon QCert BlockDiagMemory
open CentralTargetRates DirectionalCalibration NoncommutingTargetRates
open scoped ENNReal Kronecker ComplexOrder
variable {T I D G : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype G] [DecidableEq G]
open scoped MatrixOrder
variable {U : CPTPMap (I × G) (D × G)} {X : T → Sq I} {Y : T → Sq D} {H : T → Sq G}
variable {M : Sq G} {W : CPTPMap I D}

theorem support_range (hx : ∀ i, IsQuantumState (X i)) (hk : ∀ i, (H i).PosDef)
    (hu : ∀ i, U.apply (X i ⊗ₖ H i) = Y i ⊗ₖ H i)
    (hm : IsQuantumState M) (hW : ∀ Z : Sq I, W.apply Z =
      ∑ a : G, (U.apply (Z ⊗ₖ M)).submatrix (fun x => (x,a)) (fun x => (x,a))) (i : T) :
    LinearMap.range (W.apply (X i)).mulVecLin ≤ LinearMap.range (Y i).mulVecLin := by
  let V := CPTPMap.ofIsometry (env := G) (1 : Sq (D × G)) (by simp)
  have he (A : Sq (D × G)) : V.apply A =
      ∑ a : G, A.submatrix (fun x => (x,a)) (fun x => (x,a)) := by
    ext x y
    unfold V
    rw [CPTPMap.ofIsometry_apply]
    simp only [conjTranspose_one,Matrix.one_mul,Matrix.mul_one,Matrix.sum_apply,
      Matrix.submatrix_apply]
  have hH : LinearMap.range (H i).mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr (hk i).isUnit)
  have h := channel_range_mono (V.comp U) ((hx i).1.kronecker hm.1)
    ((hx i).1.kronecker (hk i).posSemidef) (tensor_le_range le_rfl (by rw [hH]; exact le_top))
  rw [CPTPMap.comp_apply,CPTPMap.comp_apply,he,← hW,hu] at h
  have ht : V.apply (Y i ⊗ₖ H i) = (H i).trace • Y i := by
    rw [he]
    ext x y
    simp only [Matrix.sum_apply,Matrix.submatrix_apply,kroneckerMap_apply,← Finset.mul_sum,
      Matrix.smul_apply,smul_eq_mul,Matrix.trace,Matrix.diag_apply,mul_comm]
  rw [ht] at h
  refine h.trans ?_
  rintro _ ⟨v,rfl⟩
  refine ⟨(H i).trace • v,?_⟩
  rw [map_smul,mulVecLin_apply,mulVecLin_apply,smul_mulVec]

theorem support_kraus (hx : ∀ i, IsQuantumState (X i)) (hk : ∀ i, (H i).PosDef)
    (hu : ∀ i, U.apply (X i ⊗ₖ H i) = Y i ⊗ₖ H i)
    (hm : IsQuantumState M) (hW : ∀ Z : Sq I, W.apply Z =
      ∑ a : G, (U.apply (Z ⊗ₖ M)).submatrix (fun x => (x,a)) (fun x => (x,a))) (i : T)
    (k : Fin W.krausLen) {v : I → ℂ} (hv : v ∈ LinearMap.range (X i).mulVecLin) :
    W.kraus k *ᵥ v ∈ LinearMap.range (Y i).mulVecLin :=
  support_range hx hk hu hm hW i (kraus_mem_range W (hx i).1 k hv)

end CatalyticStructure

namespace CatalyticStructure
open Matrix QuantumCommon QCert BlockDiagMemory
open CentralTargetRates DirectionalCalibration NoncommutingTargetRates
open scoped ENNReal Kronecker ComplexOrder
variable {T I D G : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype G] [DecidableEq G]
open scoped MatrixOrder

omit [DecidableEq I] in
theorem kernel_square {X P : Sq I} (hp : Anchor.KernelProj X P) : P * P = P := by
  classical
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec]
  exact hp.2.2 _ (by rw [Matrix.mulVec_mulVec,hp.2.1,Matrix.zero_mulVec])

theorem compression_trace {A P : Sq I} (ha : A.PosSemidef)
    (hp : P.IsHermitian) (hs : P * P = P) :
    (P * A * P).trace.re ≤ A.trace.re := by
  have hx : (1-P) * (1-P) = 1-P := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,hs,sub_self,sub_zero]
  have h := (ha.mul_mul_conjTranspose_same (1-P)).trace_nonneg
  rw [conjTranspose_sub,conjTranspose_one,hp.eq,Matrix.trace_mul_cycle,hx,
    Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub] at h
  rw [Matrix.trace_mul_cycle,hs]
  exact sub_nonneg.mp (Complex.nonneg_iff.mp h).1

variable {U : CPTPMap (I × G) (D × G)} {X : T → Sq I} {Y : T → Sq D} {H : T → Sq G}
    {o i : T} {P : Sq I} {Q : Sq D}

theorem support_clip (hx : ∀ i, IsQuantumState (X i)) (hk : ∀ i, (H i).PosDef)
    (hu : ∀ i, U.apply (X i ⊗ₖ H i) = Y i ⊗ₖ H i)
    (hp : Anchor.KernelProj (X o) P) (hq : Anchor.KernelProj (Y o) Q) (i : T) :
    (Q ⊗ₖ (1 : Sq G)) * U.apply ((P * X i * P) ⊗ₖ H i) * (Q ⊗ₖ (1 : Sq G)) =
      (Q * Y i * Q) ⊗ₖ H i := by
  let R := fun k => (U.kraus k)ᴴ * (Q ⊗ₖ (1 : Sq G))
  have hr (k) : R k = (U.kraus k)ᴴ * (Q ⊗ₖ (1 : Sq G)) := rfl
  have eq (j : T) : Anchor.act U.kraus (X j ⊗ₖ H j) = Y j ⊗ₖ H j := hu j
  have pr := Anchor.anchorKill hp hq hr (hx o).1 (hk o) (eq o)
  have hc := Anchor.compressEq hp.1 hq.1 hr pr (eq i)
  rw [← hc]
  simp only [CPTPMap.apply,CPMap.apply,Matrix.mul_sum,Matrix.sum_mul,R,conjTranspose_mul,
    conjTranspose_kronecker,conjTranspose_one,conjTranspose_conjTranspose,hq.1.eq,
    Matrix.mul_assoc]

end CatalyticStructure

namespace CatalyticStructure
open Matrix QuantumCommon QCert BlockDiagMemory
open CentralTargetRates DirectionalCalibration NoncommutingTargetRates
open scoped ENNReal Kronecker ComplexOrder
variable {T I D G : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype G] [DecidableEq G]
open scoped MatrixOrder
variable {U : CPTPMap (I × G) (D × G)} {X : T → Sq I} {Y : T → Sq D} {H : T → Sq G}
    {o i : T} {P : Sq I} {Q : Sq D} {A : Sq I} {E : Sq D} {p : ℝ}

theorem support_trace (hx : ∀ i, IsQuantumState (X i)) (hk : ∀ i, (H i).PosDef)
    (hu : ∀ i, U.apply (X i ⊗ₖ H i) = Y i ⊗ₖ H i)
    (hp : Anchor.KernelProj (X o) P) (hq : Anchor.KernelProj (Y o) Q)
    (hP : P * X i * P = p • A) (hQ : Q * Y i * Q = p • E)
    (hA : A.trace = 1) (hi : (H i).trace = 1) (hr : 0 < p) :
    E.trace.re ≤ 1 := by
  have hX : (P * X i * P).PosSemidef := by
    simpa only [hp.1.eq] using (hx i).1.mul_mul_conjTranspose_same P
  have hq' : (Q ⊗ₖ (1 : Sq G)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_kronecker,hq.1.eq,conjTranspose_one]
  have hs : (Q ⊗ₖ (1 : Sq G)) * (Q ⊗ₖ (1 : Sq G)) = Q ⊗ₖ (1 : Sq G) := by
    rw [← mul_kronecker_mul,kernel_square hq,Matrix.one_mul]
  have h := compression_trace (U.apply_posSemidef (hX.kronecker (hk i).posSemidef)) hq' hs
  rw [support_clip hx hk hu hp hq i,U.apply_trace,hP,hQ,trace_kronecker,
    trace_kronecker,hi,mul_one,mul_one,trace_smul,trace_smul,hA] at h
  rw [Complex.smul_re,Complex.smul_re,Complex.one_re,smul_eq_mul,smul_eq_mul] at h
  exact (mul_le_mul_iff_right₀ hr).mp h

end CatalyticStructure
