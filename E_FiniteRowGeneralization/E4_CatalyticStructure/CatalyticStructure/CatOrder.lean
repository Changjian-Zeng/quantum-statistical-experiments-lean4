import NoncommutingTargetRates

namespace CatalyticStructure
open Matrix QuantumCommon QCert BlockDiagMemory
open CentralTargetRates DirectionalCalibration NoncommutingTargetRates
open scoped ENNReal Kronecker ComplexOrder
variable {T I D G : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype G] [DecidableEq G]
open scoped MatrixOrder

def OrderGrid (Z : T → T → Sq D) : Sq (T × D) :=
  Matrix.of fun x y => Z x.1 y.1 x.2 y.2

omit [DecidableEq I] [Fintype D] [DecidableEq D] in
theorem grid_pos {A : Sq I} (ha : A.PosSemidef)
    {H : Type} [Fintype H] (Z : T → H → Matrix D I ℂ) :
    (OrderGrid (fun i j => ∑ k, Z i k * A * (Z j k)ᴴ)).PosSemidef := by
  let W (k : H) : Matrix (T × D) I ℂ := Matrix.of fun x y => Z x.1 k x.2 y
  have he : OrderGrid (fun i j => ∑ k, Z i k * A * (Z j k)ᴴ) = ∑ k, W k * A * (W k)ᴴ := by
    ext i j
    simp only [OrderGrid,Matrix.of_apply,Matrix.sum_apply,Matrix.mul_apply,
      Matrix.conjTranspose_apply,W]
  rw [he]
  exact Matrix.posSemidef_sum _ fun k _ => ha.mul_mul_conjTranspose_same _

theorem order_expand (U : CPTPMap I D) (A H K : Sq I) (B C : Sq D) :
    ∑ k, (U.kraus k * H - B * U.kraus k) * A * (U.kraus k * K - C * U.kraus k)ᴴ =
    U.apply (H * A * Kᴴ) - B * U.apply (A * Kᴴ) -
      (U.apply (H * A) * Cᴴ - B * U.apply A * Cᴴ) := by
  simp only [CPTPMap.apply,CPMap.apply,conjTranspose_sub,conjTranspose_mul,Matrix.sub_mul,
    Matrix.mul_sub,Finset.sum_sub_distrib,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]

theorem order_residual (U : CPTPMap I D) {A : Sq I} (ha : A.PosSemidef)
    (H : T → Sq I) (B : T → Sq D) (V : T → T → Sq D)
    (hc : ∀ i j, U.apply (H i * A) * (B j)ᴴ = V i j)
    (hd : ∀ i j, B i * U.apply A * (B j)ᴴ = V i j) :
    OrderGrid V ≤ OrderGrid (fun i j => U.apply (H i * A * (H j)ᴴ)) := by
  let Z (i : T) (k : Fin U.krausLen) := U.kraus k * H i - B i * U.kraus k
  have he (i j : T) : B i * U.apply (A * (H j)ᴴ) = V i j := by
    have h := congrArg Matrix.conjTranspose ((hc j i).trans (hd j i).symm)
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,CPTPMap.apply_conjTranspose,
      ha.isHermitian.eq,← Matrix.mul_assoc] at h
    exact h.trans (hd i j)
  have hh (i j : T) : ∑ k, Z i k * A * (Z j k)ᴴ =
      U.apply (H i * A * (H j)ᴴ) - V i j := by
    unfold Z
    rw [order_expand,he,hc,hd,sub_self,sub_zero]
  apply Matrix.le_iff.mpr
  have hf := grid_pos ha Z
  simp only [hh] at hf
  exact hf

end CatalyticStructure

namespace CatalyticStructure
open Matrix QuantumCommon QCert BlockDiagMemory
open CentralTargetRates DirectionalCalibration NoncommutingTargetRates
open scoped ENNReal Kronecker ComplexOrder
variable {T I D G : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype G] [DecidableEq G]
open scoped MatrixOrder
variable {U : CPTPMap (I × G) (D × G)} {A B : Sq I} {E F Q : Sq D}
    {M J N : Sq G} {L : T → Sq I} {R : T → Sq D}

theorem order_cross (hm : M.PosSemidef) (hj : J.IsHermitian) (hq : Q.IsHermitian)
    (hn : N.IsHermitian) (hf : F.IsHermitian) (hM : M * J * N * J * M = M)
    (hr : ∀ i, U.apply (L i ⊗ₖ M) * (Q ⊗ₖ J) = R i ⊗ₖ (M * J)) (i j : T) :
    U.apply (L i ⊗ₖ M) * (((R j * F) ⊗ₖ (M * J * N)) * (Q ⊗ₖ J))ᴴ =
      (R i * F * (R j)ᴴ) ⊗ₖ M := by
  rw [conjTranspose_mul,conjTranspose_kronecker,hq.eq,hj.eq,← Matrix.mul_assoc,hr,
    conjTranspose_kronecker,conjTranspose_mul,conjTranspose_mul,conjTranspose_mul,
    hf.eq,hn.eq,hj.eq,hm.isHermitian.eq,← mul_kronecker_mul]
  simp only [← Matrix.mul_assoc,hM]

theorem order_center (hm : M.PosSemidef) (hj : J.IsHermitian) (hq : Q.IsHermitian)
    (hn : N.IsHermitian) (hf : F.IsHermitian) (hM : M * J * N * J * M = M)
    (hF : F * E * F = F)
    (he : (Q ⊗ₖ J) * U.apply (A ⊗ₖ M) * (Q ⊗ₖ J) = E ⊗ₖ (J * M * J))
    (V W : Sq D) :
    ((V * F) ⊗ₖ (M * J * N)) * (Q ⊗ₖ J) * U.apply (A ⊗ₖ M) *
      (((W * F) ⊗ₖ (M * J * N)) * (Q ⊗ₖ J))ᴴ = (V * F * Wᴴ) ⊗ₖ M := by
  have hV : V * F * E * F = V * F := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc F,hF]
  rw [conjTranspose_mul,conjTranspose_kronecker,hq.eq,hj.eq,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (Q ⊗ₖ J) (U.apply _),Matrix.mul_assoc _ ((Q ⊗ₖ J) * _),he,
    conjTranspose_kronecker,conjTranspose_mul,conjTranspose_mul,conjTranspose_mul,
    hf.eq,hn.eq,hj.eq,hm.isHermitian.eq,← mul_kronecker_mul,← mul_kronecker_mul]
  simp only [← Matrix.mul_assoc,hM,hV]

theorem order_grid
    (ha : A.PosSemidef) (hm : M.PosSemidef)
    (hj : J.IsHermitian) (hq : Q.IsHermitian) (hn : N.IsHermitian)
    (hb : B.IsHermitian) (hf : F.IsHermitian)
    (hM : M * J * N * J * M = M) (hF : F * E * F = F)
    (hl : ∀ i, L i * B * A = L i)
    (hr : ∀ i, U.apply (L i ⊗ₖ M) * (Q ⊗ₖ J) = R i ⊗ₖ (M * J))
    (he : (Q ⊗ₖ J) * U.apply (A ⊗ₖ M) * (Q ⊗ₖ J) = E ⊗ₖ (J * M * J)) :
    OrderGrid (fun i j => (R i * F * (R j)ᴴ) ⊗ₖ M) ≤
    OrderGrid (fun i j => U.apply ((L i * B * (L j)ᴴ) ⊗ₖ M)) := by
  let H (i : T) := (L i * B) ⊗ₖ (1 : Sq G)
  let C (i : T) := ((R i * F) ⊗ₖ (M * J * N)) * (Q ⊗ₖ J)
  have hH (i : T) : H i * (A ⊗ₖ M) = L i ⊗ₖ M := by
    unfold H
    rw [← mul_kronecker_mul,hl,Matrix.one_mul]
  have hD (i j : T) : H i * (A ⊗ₖ M) * (H j)ᴴ = (L i * B * (L j)ᴴ) ⊗ₖ M := by
    rw [hH]
    unfold H
    rw [conjTranspose_kronecker,conjTranspose_mul,hb.eq,conjTranspose_one,
      ← mul_kronecker_mul,Matrix.mul_one,← Matrix.mul_assoc]
  have h := order_residual U (ha.kronecker hm) H C
    (fun i j => (R i * F * (R j)ᴴ) ⊗ₖ M)
    (by intro i j; rw [hH]; exact order_cross hm hj hq hn hf hM hr i j)
    (fun i j => order_center hm hj hq hn hf hM hF he (R i) (R j))
  simp only [hD] at h
  exact h

end CatalyticStructure

namespace CatalyticStructure
open Matrix QuantumCommon QCert BlockDiagMemory
open CentralTargetRates DirectionalCalibration NoncommutingTargetRates
open scoped ENNReal Kronecker ComplexOrder
variable {T I D G : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype G] [DecidableEq G]
open scoped MatrixOrder

omit [Fintype D] [DecidableEq D] [DecidableEq I] in
theorem order_sum_diagonal {A B : Sq D} (h : A ≤ B) (e : I → T → D) :
    ∑ a, A.submatrix (e a) (e a) ≤ ∑ a, B.submatrix (e a) (e a) := by
  apply Matrix.le_iff.mpr
  rw [← Finset.sum_sub_distrib]
  exact Matrix.posSemidef_sum _ fun a _ => (Matrix.le_iff.mp h).submatrix (e a)

omit [Fintype D] [DecidableEq D] [DecidableEq G] in
theorem grid_partial {A B : T → T → Sq (D × G)} (h : OrderGrid A ≤ OrderGrid B) :
    OrderGrid (fun i j => ∑ a, (A i j).submatrix (fun x => (x,a)) (fun x => (x,a))) ≤
    OrderGrid (fun i j => ∑ a, (B i j).submatrix (fun x => (x,a)) (fun x => (x,a))) := by
  let e := fun (a : G) (x : T × D) => (x.1,x.2,a)
  have he (Z : T → T → Sq (D × G)) :
      OrderGrid (fun i j => ∑ a, (Z i j).submatrix (fun x => (x,a)) (fun x => (x,a))) =
      ∑ a, (OrderGrid Z).submatrix (e a) (e a) := by
    ext i j
    simp only [OrderGrid,Matrix.of_apply,Matrix.sum_apply,Matrix.submatrix_apply,e]
  rw [he,he]
  exact order_sum_diagonal h e

omit [DecidableEq D] in
theorem grid_trace {A B : T → T → Sq D} (h : OrderGrid A ≤ OrderGrid B) :
    Matrix.of (fun i j => (A i j).trace) ≤ Matrix.of (fun i j => (B i j).trace) := by
  let e := fun (x : D) (i : T) => (i,x)
  have he (Z : T → T → Sq D) : Matrix.of (fun i j => (Z i j).trace) =
      ∑ x, (OrderGrid Z).submatrix (e x) (e x) := by
    ext i j
    simp only [OrderGrid,Matrix.of_apply,Matrix.sum_apply,Matrix.submatrix_apply,e,
      Matrix.trace,Matrix.diag_apply]
  rw [he,he]
  exact order_sum_diagonal h e

omit [Fintype D] [DecidableEq D] [DecidableEq G] in
theorem partial_product (X : Sq D) {M : Sq G} (hm : M.trace = 1) :
    ∑ a, (X ⊗ₖ M).submatrix (fun x => (x,a)) (fun x => (x,a)) = X := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.submatrix_apply,kroneckerMap_apply,← Finset.mul_sum]
  change X i j * M.trace = _
  rw [hm,mul_one]

end CatalyticStructure

namespace CatalyticStructure
open Matrix QuantumCommon QCert BlockDiagMemory
open CentralTargetRates DirectionalCalibration NoncommutingTargetRates
open scoped ENNReal Kronecker ComplexOrder
variable {T I D G : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype G] [DecidableEq G]
open scoped MatrixOrder

theorem order_channel (U : CPTPMap (I × G) (D × G)) {M : Sq G} (hm : IsQuantumState M) :
    ∃ W : CPTPMap I D, ∀ Z : Sq I, W.apply Z =
      ∑ a : G, (U.apply (Z ⊗ₖ M)).submatrix (fun x => (x,a)) (fun x => (x,a)) := by
  obtain ⟨C,hC⟩ := append_state (fun Z : Sq I => Z) hm
  let V := CPTPMap.ofIsometry (env := G) (1 : Sq (D × G)) (by simp)
  refine ⟨V.comp (U.comp C),fun Z => ?_⟩
  rw [CPTPMap.comp_apply,CPTPMap.comp_apply,hC]
  ext i j
  rw [show V = _ from rfl,CPTPMap.ofIsometry_apply]
  simp only [Matrix.sum_apply,Matrix.submatrix_apply,conjTranspose_one,Matrix.one_mul,
    Matrix.mul_one]

theorem order_system {U : CPTPMap (I × G) (D × G)} {W : CPTPMap I D}
    {M : Sq G} {A : T → T → Sq D} {B : T → T → Sq I}
    (hm : M.trace = 1) (hW : ∀ Z : Sq I, W.apply Z =
      ∑ a : G, (U.apply (Z ⊗ₖ M)).submatrix (fun x => (x,a)) (fun x => (x,a)))
    (ho : OrderGrid (fun i j => A i j ⊗ₖ M) ≤
      OrderGrid (fun i j => U.apply (B i j ⊗ₖ M))) :
    OrderGrid A ≤ OrderGrid (fun i j => W.apply (B i j)) := by
  simpa only [partial_product _ hm,← hW] using grid_partial ho

theorem order_trace {W : CPTPMap I D} {A : T → T → Sq D} {B : T → T → Sq I}
    (h : OrderGrid A ≤ OrderGrid (fun i j => W.apply (B i j))) :
    Matrix.of (fun i j => (A i j).trace) ≤ Matrix.of (fun i j => (B i j).trace) := by
  simpa only [CPTPMap.apply_trace] using grid_trace h

end CatalyticStructure
