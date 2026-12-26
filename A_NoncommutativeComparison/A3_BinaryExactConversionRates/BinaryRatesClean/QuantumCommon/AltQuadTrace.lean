import QuantumCommon.AltSparse

/-! Signed trace representation with the input index first. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 600000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

omit [DecidableEq G] in
/-- The trace pairing is bilinear. Only the input factor is transposed. -/
theorem altQuadTrace_pair (A : Sq I) (B : Sq G) (C : Sq (I × G)) :
    ((Aᵀ ⊗ₖ B) * C).trace = (winDual C B * A).trace := by
  have h (i j : I) (k l : G) :
      linearOfChoi C (Matrix.single j i 1) l k = C (j,l) (i,k) := by
    exact congrArg (fun M : Sq (I × G) => M (j,l) (i,k)) (choi_of_linearOfChoi C)
  simp only [winDual, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.of_apply, h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => ?_
  ring

omit [DecidableEq G] in
theorem altQuadTrace_direction (x : I → ℂ) (B : Sq G) (C : Sq (I × G)) :
    (((vecMulVec x (star x))ᵀ ⊗ₖ B) * C).trace =
      star x ⬝ᵥ (winDual C B *ᵥ x) := by
  rw [altQuadTrace_pair, Matrix.mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

omit [DecidableEq G] in
theorem altQuadTrace_apply (A : Sq I) (B : Sq G) (C : Sq (I × G)) :
    ((Aᵀ ⊗ₖ B) * C).trace = (B * linearOfChoi C A).trace := by
  have hA : (∑ i, ∑ j, A j i • Matrix.single j i (1:ℂ)) = A := by
    ext i j : 1
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [altQuadTrace_pair]
  conv_rhs => rw [← hA]
  simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul,
    smul_eq_mul]
  change (∑ i, ∑ j, winDual C B i j * A j i) = ∑ i, ∑ j, A j i * winDual C B i j
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem altQuadTrace_normal (L : Sq I) (C : Sq (I × G))
    (h : ∀ i j, (∑ k, C (i,k) (j,k)) = if i = j then 1 else 0) :
    ((L ⊗ₖ (1 : Sq G)) * C).trace = L.trace := by
  have he : winDual C (1 : Sq G) = 1 := by
    ext i j : 1
    have he' (k : G) : linearOfChoi C (Matrix.single j i 1) k k = C (j,k) (i,k) :=
      congrArg (fun M : Sq (I × G) => M (j,k) (i,k)) (choi_of_linearOfChoi C)
    simp only [winDual, Matrix.of_apply, Matrix.one_mul, Matrix.trace, Matrix.diag_apply,
      he',h,Matrix.one_apply,eq_comm]
  have ht := altQuadTrace_pair Lᵀ (1 : Sq G) C
  rwa [transpose_transpose,he,Matrix.one_mul, trace_transpose] at ht

def altQuadTracePower (u : WinFace X) (q : ℚ) : Sq u.W :=
  u.columnᴴ * mpow (X 0) (-(q:ℝ)) * u.column

def altQuadTraceTerm (u : WinFace X) (q : ℚ) (x : u.W → ℂ) : ℝ :=
  (star x ⬝ᵥ (altQuadTracePower u q *ᵥ x)).re / (q:ℝ)

def altQuadTraceWeight (u : WinFace X) (v : WinFace Y) (c : ℝ) (q : ℚ) (x : u.W → ℂ) :
    Sq (u.W × v.W) :=
  (c^(-(q:ℝ)) / (q:ℝ)) • ((vecMulVec x (star x))ᵀ ⊗ₖ altQuadTracePower v q)

theorem altQuadTrace_eq (u : WinFace X) (v : WinFace Y) (c : ℝ) (q : ℚ)
    (x : u.W → ℂ) (C : Sq (u.W × v.W)) :
    altQuad u v c q x C = altQuadTraceTerm u q x -
      (altQuadTraceWeight u v c q x * C).trace.re := by
  unfold altQuad altMatrix altQuadTraceTerm altQuadTraceWeight
  dsimp only
  rw [Matrix.smul_mul, trace_smul, altQuadTrace_direction, smul_mulVec, sub_mulVec,
    smul_mulVec, dotProduct_smul, dotProduct_sub, dotProduct_smul, Complex.smul_re,
    Complex.sub_re, Complex.smul_re, Complex.smul_re]
  simp only [altQuadTracePower, smul_eq_mul, div_eq_mul_inv]
  ring

variable (u : WinFace X) (v : WinFace Y) (c : ℝ) {T : Finset ℚ}
    (S : Finset (AltTest u.W T)) (w : AltTest u.W T → ℝ)

def altQuadTraceB : ℝ :=
  ∑ j ∈ S, w j * altQuadTraceTerm u j.1.val j.2

def altQuadTraceW : Sq (u.W × v.W) :=
  ∑ j ∈ S, w j • altQuadTraceWeight u v c j.1.val j.2

omit [DecidableEq I] in
theorem altQuadTraceW_hermitian (hy : (Y 0).PosSemidef) :
    (altQuadTraceW u v c S w).IsHermitian := by
  have h (q : ℚ) : (altQuadTracePower v q).PosSemidef := by
    rw [altQuadTracePower, ← winFace_read v hy, winPower_eq]
    exact (mpow_posDef v.weakPos _).posSemidef.conjTranspose_mul_mul_same v.J
  have he (j : AltTest u.W T) :
      (w j • altQuadTraceWeight u v c j.1.val j.2).IsHermitian := by
    have hp := (posSemidef_vecMulVec_self_star j.2).transpose.kronecker (h j.1.val)
    exact (hp.1.smul (by simp [IsSelfAdjoint])).smul (by simp [IsSelfAdjoint])
  rw [altQuadTraceW,IsHermitian,conjTranspose_sum]
  exact Finset.sum_congr rfl fun j _ => (he j).eq

theorem altQuadTrace_sum (C : Sq (u.W × v.W)) :
    (∑ j ∈ S, w j * altRead u v c j C) =
      altQuadTraceB u S w - (altQuadTraceW u v c S w * C).trace.re := by
  simp only [altRead, altQuadTrace_eq, altQuadTraceB, altQuadTraceW, Matrix.sum_mul,
    Matrix.smul_mul, trace_sum, trace_smul, Complex.re_sum, Complex.smul_re,
    smul_eq_mul, mul_sub, Finset.sum_sub_distrib]

theorem altQuadTrace_margin (ε : ℝ) :
    (∀ C ∈ altDomain u v, (∑ j ∈ S, w j * altRead u v c j C) ≤ -ε) ↔
      ∀ C ∈ altDomain u v,
        altQuadTraceB u S w + ε ≤ (altQuadTraceW u v c S w * C).trace.re := by
  simp only [altQuadTrace_sum]
  exact forall_congr' fun _ => forall_congr' fun _ => by constructor <;> intro h <;> linarith

/-- The identity channel distinguishes the two choices of input indices. -/
theorem altQuadTrace_transpose_test :
    let x := ![(1:ℂ),Complex.I]
    let A := vecMulVec x (star x)
    let C := choiOnPairs (CPTPMap.id (Fin 2)).toLinearMap
    ((Aᵀ ⊗ₖ A) * C).trace = 4 ∧ ((A ⊗ₖ A) * C).trace = 0 := by
  let x := ![(1:ℂ),Complex.I]
  let A := vecMulVec x (star x)
  let C := choiOnPairs (CPTPMap.id (Fin 2)).toLinearMap
  have he : winDual C A = A := by
    rw [winDual_eq]
    change (∑ _ : Fin 1, (1 : Sq (Fin 2))ᴴ * A * 1) = A
    simp
  have h := altQuadTrace_pair Aᵀ A C
  rw [transpose_transpose,he] at h
  change ((Aᵀ ⊗ₖ A) * C).trace = 4 ∧ ((A ⊗ₖ A) * C).trace = 0
  rw [altQuadTrace_pair,he,h]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.transpose_apply,A,vecMulVec_apply]
  constructor <;> apply Complex.ext <;>
    norm_num [x,
      Complex.mul_re,Complex.mul_im,Complex.star_def]

end QuantumCommon
