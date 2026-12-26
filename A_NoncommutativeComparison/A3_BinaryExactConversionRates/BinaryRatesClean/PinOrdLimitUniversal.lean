import PinOrdLimitMargin

noncomputable section
namespace PinOrd
open Matrix QuantumCommon QCert MeasureTheory Topology Filter Set
open scoped Matrix.Norms.Frobenius ComplexConjugate
set_option maxHeartbeats 1800000

open CongruentForms BlockDiagMemory TargetForms
open scoped MatrixOrder ComplexOrder Kronecker
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

def symProject (D : Type) [Fintype D] [DecidableEq D] (n : ℕ) : Sq (Fin n → D) :=
  symColumn D n * (symColumn D n)ᴴ

theorem sym_commute (A : Sq D) (n : ℕ) :
    Commute (symProject D n) (tensorPowerMat A n) := by
  have t : symColumn D n * symAct A n = tensorPowerMat A n * symColumn D n :=
    sym_range A n
  have u : symColumn D n * symAct Aᴴ n = tensorPowerMat Aᴴ n * symColumn D n :=
    sym_range Aᴴ n
  have v := congrArg Matrix.conjTranspose u
  rw [conjTranspose_mul,conjTranspose_mul,symAct_star,tensorPowerMat_conjTranspose,
    conjTranspose_conjTranspose] at v
  unfold Commute SemiconjBy symProject
  rw [Matrix.mul_assoc,← v,← Matrix.mul_assoc,t,Matrix.mul_assoc]

theorem sym_fix (x : D → ℂ) (n : ℕ) :
    symProject D n *ᵥ (fun i => ∏ j, x (i j)) = fun i => ∏ j, x (i j) := by
  let M : Matrix (Fin n → D) Unit ℂ := Matrix.of (fun i _ => ∏ j, x (i j))
  have e : symProject D n * M = M := by
    rw [symProject,Matrix.mul_assoc]
    apply sym_projection
    intro i j h k
    simp only [M,Matrix.of_apply,word_prod x,h]
  funext i
  exact congrArg (fun N : Matrix (Fin n → D) Unit ℂ => N i ()) e

def pairedProject (D : Type) [Fintype D] [DecidableEq D] (n : ℕ) :
    Sq ((Fin n → D) × (Fin n → D)) :=
  (symProject (D × D) n).submatrix (jointWords D D n) (jointWords D D n)

theorem paired_hermitian (D : Type) [Fintype D] [DecidableEq D] (n : ℕ) :
    (pairedProject D n).IsHermitian :=
  (Matrix.posSemidef_self_mul_conjTranspose (symColumn (D × D) n)).isHermitian.submatrix _

theorem paired_square (D : Type) [Fintype D] [DecidableEq D] (n : ℕ) :
    pairedProject D n * pairedProject D n = pairedProject D n := by
  unfold pairedProject symProject
  rw [Matrix.submatrix_mul_equiv,Matrix.mul_assoc,
    ← Matrix.mul_assoc (symColumn (D × D) n)ᴴ,sym_iso,Matrix.one_mul]

theorem paired_trace (D : Type) [Fintype D] [DecidableEq D] (n : ℕ) :
    (pairedProject D n).trace = ((typeSet (D × D) n).card:ℂ) := by
  have e : (pairedProject D n).trace = (symProject (D × D) n).trace :=
    Equiv.sum_comp (jointWords D D n) (fun i => symProject (D × D) n i i)
  rw [e,symProject,trace_mul_comm,sym_iso,Matrix.trace_one,Fintype.card_coe]

theorem paired_commute (A B : Sq D) (n : ℕ) :
    Commute (pairedProject D n) (tensorPowerMat A n ⊗ₖ tensorPowerMat B n) := by
  unfold Commute SemiconjBy pairedProject
  rw [← joint_tensor,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,(sym_commute _ _).eq]

theorem paired_fix (M : Sq D) (n : ℕ) :
    pairedProject D n *ᵥ flat (tensorPowerMat M n) = flat (tensorPowerMat M n) := by
  rw [pairedProject,submatrix_mulVec_equiv]
  have e : flat (tensorPowerMat M n) ∘ (jointWords D D n).symm =
      fun i => ∏ j, flat M (i j) := rfl
  rw [e,sym_fix]
  rfl

def universal (D : Type) [Fintype D] [DecidableEq D] (n : ℕ) : Sq (Fin n → D) :=
  margin (pairedProject D n)

theorem universal_positive (D : Type) [Fintype D] [DecidableEq D] (n : ℕ) :
    0 ≤ universal D n := by
  apply margin_nonneg
  have k := posSemidef_self_mul_conjTranspose (pairedProject D n)
  rwa [(paired_hermitian D n).eq,paired_square] at k

theorem universal_commute (A : Sq D) (n : ℕ) :
    Commute (universal D n) (tensorPowerMat A n) := by
  have k := paired_commute A 1 n
  rw [tensorPowerMat_one] at k
  unfold Commute SemiconjBy universal
  rw [← margin_right,k.eq,margin_left]

theorem universal_trace (D : Type) [Fintype D] [DecidableEq D] (n : ℕ) :
    (universal D n).trace.re ≤ ((n:ℝ)+1)^(Fintype.card D ^ 2) := by
  rw [universal,margin_trace,paired_trace,Complex.natCast_re,pow_two]
  have h := type_card (D × D) n
  rw [Fintype.card_prod] at h
  exact_mod_cast h

theorem universal_bound {R : Sq D} (h : IsQuantumState R) (n : ℕ) :
    tensorPowerMat R n ≤ universal D n := by
  let M := CFC.sqrt R
  have p : Mᴴ = M := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian.eq
  have m : M * Mᴴ = R := by rw [p]; exact CFC.sqrt_mul_sqrt_self R h.1.nonneg
  let x := flat (tensorPowerMat M n)
  have e : margin (vecMulVec x (star x)) = tensorPowerMat R n := by
    unfold x
    rw [margin_flat,tensorPowerMat_conjTranspose,tensorPowerMat_mul,m]
  have t : star x ⬝ᵥ x = 1 := by
    rw [dotProduct_comm,← Matrix.trace_vecMulVec,← margin_trace,e]
    exact (tensorPowerMat_isQuantumState h n).2
  rw [← e]
  exact margin_mono (projected_outer (paired_hermitian D n) (paired_square D n) (paired_fix M n) t)

end PinOrd
#print axioms PinOrd.symProject
#print axioms PinOrd.sym_commute
#print axioms PinOrd.sym_fix
#print axioms PinOrd.pairedProject
#print axioms PinOrd.paired_hermitian
#print axioms PinOrd.paired_square
#print axioms PinOrd.paired_trace
#print axioms PinOrd.paired_commute
#print axioms PinOrd.paired_fix
#print axioms PinOrd.universal
#print axioms PinOrd.universal_positive
#print axioms PinOrd.universal_commute
#print axioms PinOrd.universal_trace
#print axioms PinOrd.universal_bound
