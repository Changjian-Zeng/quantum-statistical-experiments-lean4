import ChannelBound
import DiagonalRead

noncomputable section
namespace SingleSign
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge JointGrid WindowBridge
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {L : Type} {w : L → ℝ} {f : Packet L → ℝ} {X Y : Packet L}

theorem isometry_across (hw : OpenPowers w) (U : Matrix Y.D X.D ℂ) (hu : Uᴴ * U = 1)
    (h : ∀ i, U * X.val i = Y.val i * U) : Across w X.val Y.val := by
  let K := fun _ : Unit => U
  have hk : ∑ j, (K j)ᴴ * K j = 1 := by simp [K,hu]
  refine ⟨kraus_channel K hk,?_⟩
  intro i I _ _ T ht
  let V := (1:Sq I) ⊗ₖ U
  let A := (1:Sq I) ⊗ₖ X.val i
  let B := (1:Sq I) ⊗ₖ Y.val i
  have hv : Vᴴ * V = 1 := by
    simp only [V,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
      Matrix.one_mul,hu,one_kronecker_one]
  have e : B * V = V * A := by
    simp only [B,V,A,← mul_kronecker_mul,Matrix.one_mul,h i]
  have k : (amp I (kraus_channel K hk)).apply T = V * T * Vᴴ := by
    ext ⟨a,x⟩ ⟨b,y⟩ : 1
    rw [amp_apply,kraus_channel_apply]
    have p := congrArg (fun M => M x y) (amp_isometry_block U T a b)
    simpa only [K,V,Fintype.sum_unique,Matrix.submatrix_apply] using p.symm
  have c : B * (V * T * Vᴴ) * Bᴴ = V * (A * T * Aᴴ) * Vᴴ := by
    have q := congrArg Matrix.conjTranspose e
    rw [conjTranspose_mul,conjTranspose_mul] at q
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,e]
    simp only [Matrix.mul_assoc,q]
  rw [mul_zero,exp_zero,one_mul,k,c,gauge_iso hv (ht.mul_mul_conjTranspose_same A) (hw i).2.1]
  exact ⟨fun _ => le_rfl,fun _ => le_rfl⟩

theorem isometry_read (hw : OpenPowers w) (r : Reading w f) (U : Matrix Y.D X.D ℂ)
    (hu : Uᴴ * U = 1) (h : ∀ i, U * X.val i = Y.val i * U) : f X ≤ f Y :=
  r.mono (isometry_across hw U hu h)

theorem unitary_read (hw : OpenPowers w) (r : Reading w f) (U : Matrix Y.D X.D ℂ)
    (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1)
    (h : ∀ i, U * X.val i = Y.val i * U) : f X = f Y := by
  refine le_antisymm (isometry_read hw r U hu h) (isometry_read hw r Uᴴ ?_ ?_)
  · rw [conjTranspose_conjTranspose,hv]
  · intro i
    have e := congrArg Matrix.conjTranspose (h i)
    rw [conjTranspose_mul,conjTranspose_mul,(X.hp i).isHermitian.eq,(Y.hp i).isHermitian.eq] at e
    exact e.symm

theorem unitary_diagonal {D : Type} [Fintype D] [DecidableEq D] [Fintype L] [DecidableEq L]
    (hw : OpenPowers w) (r : Reading w f) (X : Packet L) (U : Matrix X.D D ℂ)
    (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1) (x : D → L → ℝ)
    (diag : ∀ i, Uᴴ * X.val i * U =
      Matrix.diagonal (fun j => (Real.exp (-w i * x j i / 2) : ℂ))) :
    f X = ∑ j, Real.exp (∑ i, x j i * coeff w f i) := by
  have h (i : L) : U * (Matrix.diagonal (fun j => (Real.exp (-w i * x j i / 2) : ℂ))) =
      X.val i * U := by
    rw [← diag i,← Matrix.mul_assoc,← Matrix.mul_assoc,hv,Matrix.one_mul]
  exact (unitary_read (X := diagonalPacket w x) (Y := X) hw r U hu hv h).symm.trans
    (diagonal_value hw r x)

theorem unitary_distribution {D : Type} [Fintype D] [DecidableEq D] [Fintype L] [DecidableEq L]
    (hw : OpenPowers w) (r : Reading w f) (X : Packet L) (U : Matrix X.D D ℂ)
    (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1) (d : D → L → ℝ) (hd : ∀ j i, 0 < d j i)
    (diag : ∀ i, Uᴴ * X.val i * U =
      Matrix.diagonal (fun j => ((d j i ^ (-w i / 2) : ℝ) : ℂ))) :
    f X = ∑ j, ∏ i, d j i ^ coeff w f i := by
  refine (unitary_diagonal hw r X U hu hv (fun j i => log (d j i)) ?_).trans ?_
  · intro i
    rw [diag]
    congr 1
    funext j
    rw [rpow_def_of_pos (hd j i),mul_div_assoc',mul_comm (log (d j i))]
  · apply Finset.sum_congr rfl
    intro j _
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ => (rpow_def_of_pos (hd j i) _).symm

end SingleSign

#print axioms SingleSign.isometry_across
#print axioms SingleSign.isometry_read
#print axioms SingleSign.unitary_read
#print axioms SingleSign.unitary_diagonal
#print axioms SingleSign.unitary_distribution
