import QuantumCommon.Core
import QuantumCommon.OrderDomain

/-! A fixed anchor removes both the inner blocks and the coherences
from an exterior output, even when the auxiliary states are singular. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1200000

variable {I J H τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H] {X : τ → Sq I} {Z : τ → Sq J} {K : τ → Sq H}

theorem outer_complement_psd {P : Sq I} (hp : P.IsHermitian) (ep : P * P = P) :
    (1 - P).PosSemidef := by
  have h := posSemidef_self_mul_conjTranspose (1 - P)
  rwa [conjTranspose_sub,conjTranspose_one,hp.eq,Matrix.mul_sub,Matrix.mul_one,
    Matrix.sub_mul,Matrix.one_mul,ep,sub_self,sub_zero] at h

theorem outer_cut_trace {P A : Sq I} (hp : P.IsHermitian) (ep : P * P = P)
    (ha : A.PosSemidef) : (P * A * P).trace.re ≤ A.trace.re := by
  have h := ha.mul_mul_conjTranspose_same (1-P)
  have a := (Complex.nonneg_iff.mp h.trace_nonneg).1
  have f : (1-P)ᴴ * (1-P) = 1-P := by
    rw [conjTranspose_sub,conjTranspose_one,hp.eq,Matrix.mul_sub,Matrix.mul_one,
      Matrix.sub_mul,Matrix.one_mul,ep,sub_self,sub_zero]
  rw [trace_mul_cycle,f,Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re,sub_nonneg] at a
  rwa [trace_mul_cycle,ep]

theorem outer_cut_kraus {A B : Sq I} (T : CPMap I J) (ha : A.PosSemidef)
    (hab : supportedIn A B) (he : T.apply B = 0) (r : Fin T.krausLen) :
    T.kraus r * A = 0 := by
  obtain ⟨t,ht⟩ := hab
  have h := T.apply_posSemidef ht
  rw [tiltRow,T.apply_sub,T.apply_smul,he,smul_zero] at h
  have e : T.apply A = 0 := le_antisymm (sub_nonneg.mp h.nonneg) (T.apply_posSemidef ha).nonneg
  have hn : ∀ l ∈ Finset.univ, 0 ≤ T.kraus l * A * (T.kraus l)ᴴ :=
    fun l _ => (ha.mul_mul_conjTranspose_same (T.kraus l)).nonneg
  have z := (Finset.sum_eq_zero_iff_of_nonneg hn).mp e r (Finset.mem_univ _)
  have hs := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).1.eq
  have u : T.kraus r * CFC.sqrt A = 0 := by
    apply Matrix.self_mul_conjTranspose_eq_zero.mp
    rw [conjTranspose_mul,hs,← Matrix.mul_assoc,Matrix.mul_assoc (T.kraus r) (CFC.sqrt A) (CFC.sqrt A),
      CFC.sqrt_mul_sqrt_self A ha.nonneg,z]
  rw [← CFC.sqrt_mul_sqrt_self A ha.nonneg,← Matrix.mul_assoc,u,Matrix.zero_mul]

theorem outer_cut_reduce {A B : Sq I} (T : CPMap I J) (ha : A.PosSemidef)
    (hab : supportedIn A B) (he : T.apply B = 0) (M N : Sq I) :
    T.apply (A * M + N * A) = 0 := by
  apply Finset.sum_eq_zero
  intro r _
  have h := outer_cut_kraus T ha hab he r
  have g := congrArg Matrix.conjTranspose h
  rw [conjTranspose_mul,ha.1.eq,conjTranspose_zero] at g
  rw [Matrix.mul_add,← Matrix.mul_assoc,h,Matrix.zero_mul,zero_add,← Matrix.mul_assoc,
    Matrix.mul_assoc _ A,g,Matrix.mul_zero]

theorem outer_cut_map (Φ : CPTPMap I J) {U : Sq J} (h : U.IsHermitian) (e : U * U = U) :
    ∃ T : CPMap I J, (∀ M, M.PosSemidef → (T.apply M).trace.re ≤ M.trace.re) ∧
      ∀ M, T.apply M = U * Φ.apply M * U := by
  let T : CPMap I J := ⟨Φ.krausLen, fun r => U * Φ.kraus r⟩
  have eq (M) : T.apply M = U * Φ.apply M * U := by
    simp only [T,CPMap.apply,CPTPMap.apply,conjTranspose_mul,h.eq,
      Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
  refine ⟨T,?_,eq⟩
  intro M hm
  rw [eq]
  simpa only [Φ.apply_trace] using outer_cut_trace h e (Φ.apply_posSemidef hm)

theorem outer_cut_cp (hk : ∀ i, IsQuantumState (K i)) (o : τ)
    (h : Exact (fun i => X i ⊗ₖ K i) (fun i => Z i ⊗ₖ K i))
    (hs : ∀ i, supportedIn (K i) (K o)) {P : Sq I} {Q : Sq J}
    (hp : P.IsHermitian) (ep : P * P = P) (hq : Q.IsHermitian) (eq : Q * Q = Q)
    (hd : supportedIn (1-P) (X o)) (he : Q * Z o * Q = 0) :
    ∃ T : CPMap (I × H) (J × H), (∀ M, M.PosSemidef → (T.apply M).trace.re ≤ M.trace.re) ∧
      ∀ i, T.apply ((P * X i * P) ⊗ₖ K i) = (Q * Z i * Q) ⊗ₖ K i := by
  obtain ⟨Φ,hΦ⟩ := h
  let U := Q ⊗ₖ (1 : Sq H)
  have hu : U.IsHermitian := by
    rw [IsHermitian,show U = Q ⊗ₖ (1 : Sq H) from rfl,conjTranspose_kronecker,
      hq.eq,conjTranspose_one]
  have eu : U * U = U := by
    rw [show U = Q ⊗ₖ (1 : Sq H) from rfl,← mul_kronecker_mul,eq,Matrix.one_mul]
  obtain ⟨T,ht,hT⟩ := outer_cut_map Φ hu eu
  have val (i) : T.apply (X i ⊗ₖ K i) = (Q * Z i * Q) ⊗ₖ K i := by
    rw [hT,hΦ i,show U = Q ⊗ₖ (1 : Sq H) from rfl,← mul_kronecker_mul,
      ← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  have van := val o
  rw [he,zero_kronecker] at van
  refine ⟨T,ht,fun i => ?_⟩
  have v := outer_complement_psd hp ep
  have dom := domain_tensor v (hk o).1 hd (hs i)
  have z := outer_cut_reduce T (v.kronecker (hk i).1) dom van
    (X i ⊗ₖ (1 : Sq H)) ((P * X i) ⊗ₖ (1 : Sq H))
  have id : ((1-P) ⊗ₖ K i) * (X i ⊗ₖ (1 : Sq H)) +
        ((P * X i) ⊗ₖ (1 : Sq H)) * ((1-P) ⊗ₖ K i) =
        (X i ⊗ₖ K i) - ((P * X i * P) ⊗ₖ K i) := by
    rw [← mul_kronecker_mul,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,
      Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one]
    ext ⟨a,b⟩ ⟨c,d⟩ : 1
    simp only [Matrix.add_apply, Matrix.sub_apply, kroneckerMap_apply]
    ring
  rw [id,T.apply_sub,val] at z
  exact (sub_eq_zero.mp z).symm

theorem outer_cut (_hx : ∀ i, IsQuantumState (X i)) (_hz : ∀ i, IsQuantumState (Z i))
    (hk : ∀ i, IsQuantumState (K i)) (o : τ)
    (h : Exact (fun i => X i ⊗ₖ K i) (fun i => Z i ⊗ₖ K i))
    (hs : ∀ i, supportedIn (K i) (K o)) {P : Sq I} {Q : Sq J}
    (hp : P.IsHermitian) (ep : P * P = P) (hq : Q.IsHermitian) (eq : Q * Q = Q)
    (hd : supportedIn (1-P) (X o)) (he : Q * Z o * Q = 0) :
    ∃ T : Sq (I × H) →ₗ[ℂ] Sq (J × H), (∀ M, M.PosSemidef → (T M).PosSemidef) ∧
      (∀ M, M.PosSemidef → (T M).trace.re ≤ M.trace.re) ∧
      ∀ i, T ((P * X i * P) ⊗ₖ K i) = (Q * Z i * Q) ⊗ₖ K i := by
  obtain ⟨T,ht,hT⟩ := outer_cut_cp hk o h hs hp ep hq eq hd he
  exact ⟨T.toLinearMap,fun _ g => T.apply_posSemidef g,ht,hT⟩

end QuantumCommon
