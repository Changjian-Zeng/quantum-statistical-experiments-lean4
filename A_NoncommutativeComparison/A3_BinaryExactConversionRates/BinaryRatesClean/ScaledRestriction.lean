import WordTransport

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1500000

variable {I G E : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

theorem scaled_hit {D T : Type} [Fintype T] {A : Sq I} {B : Sq G}
    {U : Matrix I D ℂ} {V : Matrix G T ℂ} {W : Matrix G I ℂ} {c : ℝ}
    (ha : A.PosSemidef) (u : binFlagProj A * U = U) (v : V * Vᴴ * B = B)
    (le : W * A * Wᴴ ≤ c • B) :
    V * (Vᴴ * W * U) = W * U := by
  let P := 1 - V * Vᴴ
  have pb : P * (c • B) = 0 := by
    rw [Matrix.mul_smul, show P = 1 - V * Vᴴ by rfl, Matrix.sub_mul, Matrix.one_mul, v,
      sub_self, smul_zero]
  have q := (Matrix.le_iff.mp le).mul_mul_conjTranspose_same P
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.le_iff, pb, Matrix.zero_mul] at q
  have zero : P * W * A * (P * W)ᴴ = 0 := by
    apply le_antisymm _ (ha.mul_mul_conjTranspose_same (P * W)).nonneg
    simpa only [conjTranspose_mul, Matrix.mul_assoc] using q
  have root : P * W * CFC.sqrt A = 0 := by
    apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
    rw [conjTranspose_mul, (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq,
      ← Matrix.mul_assoc, Matrix.mul_assoc (P * W) (CFC.sqrt A), CFC.sqrt_mul_sqrt_self A ha.nonneg,
      zero, Matrix.trace_zero]
  obtain ⟨R,hr⟩ := binFlagProj_factor A
  have killed : P * W * U = 0 := by
    rw [← u, hr, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← CFC.sqrt_mul_sqrt_self A ha.nonneg, ← Matrix.mul_assoc, root,
      Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  rw [show P = 1 - V * Vᴴ by rfl, Matrix.sub_mul, Matrix.one_mul,
    Matrix.sub_mul, sub_eq_zero] at killed
  simpa only [Matrix.mul_assoc] using killed.symm

variable [Fintype E] {K : E → Matrix G I ℂ}

omit [DecidableEq G] in
theorem scaled_gram {D T : Type} [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]
    {U : Matrix I D ℂ} {V : Matrix G T ℂ} {L : E → Matrix T D ℂ}
    (hk : ∑ e, (K e)ᴴ * K e = 1) (u : Uᴴ * U = 1) (v : Vᴴ * V = 1)
    (a : ∀ e, V * L e = K e * U) :
    ∑ e, (L e)ᴴ * L e = 1 := by
  calc
    _ = ∑ e, (K e * U)ᴴ * (K e * U) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← a, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, v, Matrix.one_mul]
    _ = Uᴴ * (∑ e, (K e)ᴴ * K e) * U := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hk, Matrix.mul_one, u]

theorem scaled_restriction (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hZ : LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (hY : LinearMap.range (Y 0).mulVecLin ≤ LinearMap.range (Y 1).mulVecLin)
    (u : Charts Z) (v : Charts Y) {r : ℝ} (hk : ∑ e, (K e)ᴴ * K e = 1)
    (ha : ∑ e, K e * Z 0 * (K e)ᴴ = Y 0)
    (hb : ∑ e, K e * Z 1 * (K e)ᴴ ≤ Real.exp r • Y 1) :
    ∃ (L : E → Matrix (v.D 1) (u.D 1) ℂ) (M : E → Matrix v.F u.F ℂ),
      (∑ e, (L e)ᴴ * L e = 1) ∧ (∑ e, (M e)ᴴ * M e = 1) ∧
      (∑ e, M e * baseState u * (M e)ᴴ = baseState v) ∧
      ∀ e, L e * (L e)ᴴ ≤ 1 ∧ L e * u.X 1 * (L e)ᴴ ≤ Real.exp r • v.X 1 ∧
        L e * u.J 1 = v.J 1 * M e := by
  let L := fun e => (v.A 1)ᴴ * K e * u.A 1
  let M := fun e => v.Hᴴ * K e * u.H
  have a (e : E) : K e * Z 0 * (K e)ᴴ ≤ (1 : ℝ) • Y 0 := by
    rw [one_smul, ← ha]
    exact Finset.single_le_sum (fun j _ =>
      ((hz 0).1.mul_mul_conjTranspose_same (K j)).nonneg) (Finset.mem_univ e)
  have b (e : E) : K e * Z 1 * (K e)ᴴ ≤ Real.exp r • Y 1 :=
    (Finset.single_le_sum (fun j _ =>
      ((hz 1).1.mul_mul_conjTranspose_same (K j)).nonneg) (Finset.mem_univ e)).trans hb
  have fixed (i : Fin 2) : binFlagProj (Z i) * u.A i = u.A i := by
    rw [← u.range_eq, Matrix.mul_assoc, u.iso, Matrix.mul_one]
  have lift (e : E) : v.A 1 * L e = K e * u.A 1 := by
    refine scaled_hit (hz 1).1 (fixed 1) ?_ (b e)
    rw [v.range_eq, binFlagProj_fix]
  have lifted (e : E) : v.H * M e = K e * u.H := by
    refine scaled_hit (hz 0).1 ?_ ?_ (a e)
    · rw [← u.factor 0, ← Matrix.mul_assoc, fixed]
    · rw [← base_restore hy hY v, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.mul_assoc v.H, v.hi, Matrix.mul_one]
  have hl := scaled_gram hk (u.iso 1) (v.iso 1) lift
  have hm := scaled_gram hk u.hi v.hi lifted
  refine ⟨L,M,hl,hm,?_,fun e => ⟨?_,?_,?_⟩⟩
  · change _ = v.Hᴴ * Y 0 * v.H
    rw [← ha, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← base_restore hz hZ u]
    simp only [M, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  · have le : (L e)ᴴ * L e ≤ 1 := by
      rw [← hl]
      exact Finset.single_le_sum (fun j _ =>
        (Matrix.posSemidef_conjTranspose_mul_self (L j)).nonneg) (Finset.mem_univ e)
    have d := contraction_conjTranspose_mul_self (M := (L e)ᴴ)
      (by rw [conjTranspose_conjTranspose]; exact Matrix.le_iff.mp le)
    rw [conjTranspose_conjTranspose] at d
    exact Matrix.le_iff.mpr d
  · have d := (Matrix.le_iff.mp (b e)).conjTranspose_mul_mul_same (v.A 1)
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.le_iff, Matrix.mul_smul, Matrix.smul_mul,
      ← u.restore hz 1] at d
    simpa only [L, Charts.X, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      using d
  · rw [show L e = (v.A 1)ᴴ * K e * u.A 1 by rfl, Matrix.mul_assoc, u.factor,
      Matrix.mul_assoc, ← lifted, ← Matrix.mul_assoc, Charts.J]

end AnchorLift
#print axioms AnchorLift.scaled_hit
#print axioms AnchorLift.scaled_gram
#print axioms AnchorLift.scaled_restriction
