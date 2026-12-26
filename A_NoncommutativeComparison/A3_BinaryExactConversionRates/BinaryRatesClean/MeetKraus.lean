import ArcResult

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {I G E : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G}

def meetKraus (u : Charts Z) (v : Charts B) (K : E → Matrix G I ℂ) (e : E) :
    Matrix v.F u.F ℂ := v.Hᴴ * K e * u.H

variable [Fintype E] {K : E → Matrix G I ℂ}

omit [DecidableEq G] in
theorem kraus_annihilate {X : Sq I} {Y P : Sq G} (hx : X.PosSemidef)
    (h : ∑ e, K e * X * (K e)ᴴ = Y) (p : P * Y = 0) (e : E) :
    P * K e * X = 0 := by
  have le : K e * X * (K e)ᴴ ≤ Y := by
    rw [← h]
    exact Finset.single_le_sum (fun a _ =>
      (hx.mul_mul_conjTranspose_same (K a)).nonneg) (Finset.mem_univ e)
  have q := (Matrix.le_iff.mp le).mul_mul_conjTranspose_same P
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.le_iff, p, Matrix.zero_mul] at q
  have zero : P * K e * X * (P * K e)ᴴ = 0 := by
    apply le_antisymm _ (hx.mul_mul_conjTranspose_same (P * K e)).nonneg
    simpa only [conjTranspose_mul, Matrix.mul_assoc] using q
  have root : P * K e * CFC.sqrt X = 0 := by
    apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
    rw [conjTranspose_mul, (CFC.sqrt_nonneg X).posSemidef.isHermitian.eq,
      ← Matrix.mul_assoc, Matrix.mul_assoc (P * K e) (CFC.sqrt X), CFC.sqrt_mul_sqrt_self X hx.nonneg,
      zero, Matrix.trace_zero]
  calc
    _ = P * K e * (CFC.sqrt X * CFC.sqrt X) := by rw [CFC.sqrt_mul_sqrt_self X hx.nonneg]
    _ = 0 := by rw [← Matrix.mul_assoc, root, Matrix.zero_mul]

theorem kraus_support (u : Charts Z) (v : Charts B) (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (B i)) (hb : ∀ i, ∑ e, K e * Z i * (K e)ᴴ = B i)
    (i : Fin 2) (e : E) : binFlagProj (B i) * (K e * u.A i) = K e * u.A i := by
  let P := 1 - binFlagProj (B i)
  have pv : P * v.A i = 0 := by
    rw [show P = 1 - v.A i * (v.A i)ᴴ by rw [v.range_eq],
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, v.iso, Matrix.mul_one, sub_self]
  have pb : P * B i = 0 := by
    rw [← v.restore hy i, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pv, Matrix.zero_mul,
      Matrix.zero_mul]
  have q := kraus_annihilate (hz i).1 (hb i) pb e
  obtain ⟨R, hr⟩ := binFlagProj_factor (Z i)
  have ar : Z i * R * u.A i = u.A i := by
    rw [← hr, ← u.range_eq, Matrix.mul_assoc, u.iso, Matrix.mul_one]
  have killed : P * (K e * u.A i) = 0 := by
    rw [← ar, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, q,
      Matrix.zero_mul, Matrix.zero_mul]
  rw [show P = 1 - binFlagProj (B i) by rfl, Matrix.sub_mul, Matrix.one_mul,
    sub_eq_zero] at killed
  exact killed.symm

theorem meet_kraus (u : Charts Z) (v : Charts B) (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (B i)) (hk : ∑ e, (K e)ᴴ * K e = 1)
    (hb : ∀ i, ∑ e, K e * Z i * (K e)ᴴ = B i) :
    (∀ e, K e * u.H = v.H * meetKraus u v K e) ∧
    ∑ e, (meetKraus u v K e)ᴴ * meetKraus u v K e = 1 := by
  have hit (i : Fin 2) (e : E) : binFlagProj (B i) * (K e * u.H) = K e * u.H := by
    rw [← u.factor i, ← Matrix.mul_assoc (K e), ← Matrix.mul_assoc, kraus_support u v hz hy hb]
  have factor (e : E) : K e * u.H = v.H * meetKraus u v K e := by
    have eq := meet_columns v.common (hit 0 e) (hit 1 e)
    simpa only [meetKraus, Matrix.mul_assoc] using eq.symm
  refine ⟨factor, ?_⟩
  calc
    _ = ∑ e, (K e * u.H)ᴴ * (K e * u.H) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [factor, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc v.Hᴴ, v.hi,
        Matrix.one_mul]
    _ = u.Hᴴ * (∑ e, (K e)ᴴ * K e) * u.H := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hk, Matrix.mul_one, u.hi]

end ArcOrder
#print axioms ArcOrder.meetKraus
#print axioms ArcOrder.kraus_annihilate
#print axioms ArcOrder.kraus_support
#print axioms ArcOrder.meet_kraus
