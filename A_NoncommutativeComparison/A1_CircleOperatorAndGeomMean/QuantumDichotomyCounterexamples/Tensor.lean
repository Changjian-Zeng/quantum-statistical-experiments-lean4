import Power

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder
namespace QCert

def IxPow (I : Type) (n : ℕ) : Type := Nat.rec Unit (fun _ T => I × T) n

variable {I : Type}

instance ixFinite [Fintype I] (n : ℕ) : Fintype (IxPow I n) :=
  Nat.rec (motive := fun k => Fintype (IxPow I k)) (inferInstanceAs (Fintype Unit))
    (fun k ih => by
      letI : Fintype (IxPow I k) := ih
      exact inferInstanceAs (Fintype (I × IxPow I k))) n

instance ixDecEq [DecidableEq I] (n : ℕ) : DecidableEq (IxPow I n) :=
  Nat.rec (motive := fun k => DecidableEq (IxPow I k)) (inferInstanceAs (DecidableEq Unit))
    (fun k ih => by
      letI : DecidableEq (IxPow I k) := ih
      exact inferInstanceAs (DecidableEq (I × IxPow I k))) n

instance ixNonempty [Nonempty I] (n : ℕ) : Nonempty (IxPow I n) :=
  Nat.rec (motive := fun k => Nonempty (IxPow I k)) (inferInstanceAs (Nonempty Unit))
    (fun k ih => by
      let _ : Nonempty (IxPow I k) := ih
      exact inferInstanceAs (Nonempty (I × IxPow I k))) n

/-- The zeroth tensor power is a one-dimensional identity. -/
def tpow (A : Sq I) (n : ℕ) : Sq (IxPow I n) :=
  Nat.rec (motive := fun k => Sq (IxPow I k)) (1 : Sq Unit) (fun _ E => A ⊗ₖ E) n

theorem tpow_zero (A : Sq I) : tpow A 0 = (1 : Sq Unit) := rfl

theorem tpow_succ (A : Sq I) (n : ℕ) : tpow A (n+1) = A ⊗ₖ tpow A n := rfl

theorem tpow_pd {A : Sq I} (ha : A.PosDef) (n : ℕ) : (tpow A n).PosDef := by
  induction n with
  | zero => exact (PosDef.one : (1 : Sq Unit).PosDef)
  | succ n ih => exact ha.kronecker ih

theorem tpow_psd {A : Sq I} (ha : A.PosSemidef) (n : ℕ) : (tpow A n).PosSemidef := by
  induction n with
  | zero => exact (PosSemidef.one : (1 : Sq Unit).PosSemidef)
  | succ n ih => exact ha.kronecker ih

theorem tpow_mono {L A : Sq I} (hl : L.PosSemidef) (ha : (A-L).PosSemidef) (n : ℕ) :
    (tpow A n - tpow L n).PosSemidef := by
  have hp : A.PosSemidef := by simpa only [sub_add_cancel] using ha.add hl
  induction n with
  | zero =>
    change ((1 : Sq Unit) - 1).PosSemidef
    rw [sub_self]
    exact PosSemidef.zero
  | succ n ih =>
    have he : tpow A (n+1) - tpow L (n+1) =
        ((A-L) ⊗ₖ tpow A n) + (L ⊗ₖ (tpow A n - tpow L n)) := by
      ext ⟨i,j⟩ ⟨u,v⟩
      change A i u * tpow A n j v - L i u * tpow L n j v =
        (A i u - L i u) * tpow A n j v + L i u * (tpow A n j v - tpow L n j v)
      ring
    rw [he]
    exact (ha.kronecker (tpow_psd hp n)).add (hl.kronecker ih)

variable [Fintype I]

theorem tpow_trace (A : Sq I) (n : ℕ) : (tpow A n).trace = A.trace ^ n := by
  induction n with
  | zero =>
    change (1 : Sq Unit).trace = _
    simp [Matrix.trace_one]
  | succ n ih =>
    change (A ⊗ₖ tpow A n).trace = _
    rw [trace_kronecker, ih, pow_succ']

theorem tpow_trace_re {A : Sq I} (ha : A.PosSemidef) (n : ℕ) :
    (tpow A n).trace.re = A.trace.re ^ n := by
  have he : (A.trace.re : ℂ) = A.trace := by
    exact Complex.ext rfl (Complex.nonneg_iff.mp ha.trace_nonneg).2
  rw [tpow_trace, ← he, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re]

theorem tpow_mul (A B : Sq I) (n : ℕ) :
    tpow (A*B) n = tpow A n * tpow B n := by
  induction n with
  | zero => exact (Matrix.one_mul (1 : Sq Unit)).symm
  | succ n ih =>
    change (A*B) ⊗ₖ tpow (A*B) n = (A ⊗ₖ tpow A n) * (B ⊗ₖ tpow B n)
    rw [ih,mul_kronecker_mul]

variable [DecidableEq I]

omit [Fintype I] in
theorem tpow_one (n : ℕ) : tpow (1 : Sq I) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (1 : Sq I) ⊗ₖ tpow (1 : Sq I) n = (1 : Sq (I × IxPow I n))
    rw [ih,one_kronecker_one]

theorem tpow_inv {A : Sq I} (ha : A.PosDef) (n : ℕ) :
    (tpow A n)⁻¹ = tpow (A⁻¹) n := by
  apply Matrix.inv_eq_right_inv
  rw [← tpow_mul, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp ha.isUnit),
    tpow_one]

theorem tpow_mean {A B C : Sq I} (ha : A.PosDef) (he : C*A⁻¹*C = B) (n : ℕ) :
    tpow C n * (tpow A n)⁻¹ * tpow C n = tpow B n := by
  rw [tpow_inv ha, ← tpow_mul, ← tpow_mul, he]

end QCert
#print axioms QCert.IxPow
#print axioms QCert.ixFinite
#print axioms QCert.ixDecEq
#print axioms QCert.ixNonempty
#print axioms QCert.tpow
#print axioms QCert.tpow_zero
#print axioms QCert.tpow_succ
#print axioms QCert.tpow_pd
#print axioms QCert.tpow_psd
#print axioms QCert.tpow_mono
#print axioms QCert.tpow_trace
#print axioms QCert.tpow_trace_re
#print axioms QCert.tpow_mul
#print axioms QCert.tpow_one
#print axioms QCert.tpow_inv
#print axioms QCert.tpow_mean
