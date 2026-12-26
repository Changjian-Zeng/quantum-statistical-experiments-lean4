import WordAction

noncomputable section
namespace WordFixed
open Matrix QuantumCommon QCert BlockDiagMemory ConsumerResolvent
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2400000

variable {I : Type} [Fintype I] [DecidableEq I] {Z : Fin 2 → Sq I}

theorem orbit_angle_power {n : ℕ} {M : Sq (Fin n → I)}
    (hm : M ∈ arcOrbit I n) (hp : M.PosSemidef) (s : ℝ) :
    atAnglePower M s ∈ arcOrbit I n ∧ (atAnglePower M s).PosSemidef := by
  obtain ⟨J,fj,v,S,k,e⟩ := atAngle_power_spec hp
  rw [e, atAngleEval]
  constructor
  · exact (arcOrbit I n).sum_mem fun j _ => (arcOrbit I n).smul_mem (k.mem hm j) _
  · simp only [Complex.coe_smul]
    exact Matrix.posSemidef_sum _ fun j _ =>
      (atAngle_proj_pos (k.herm j) (k.idem j)).smul (Real.rpow_nonneg (k.pos j).le _)

theorem orbit_compressed_root {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
    {P : Matrix (Fin n → I) D ℂ} {M : Sq (Fin n → I)}
    (hp : Pᴴ * P = 1) (he : P * Pᴴ ∈ arcOrbit I n)
    (hm : M ∈ arcOrbit I n) (ha : M.PosSemidef) :
    P * CFC.sqrt (Pᴴ * M * P) * Pᴴ ∈ arcOrbit I n := by
  let A := Pᴴ * M * P
  have pa : A.PosSemidef := ha.conjTranspose_mul_mul_same P
  have ps : (CFC.sqrt A).PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have h := CFC.sqrt_sq _ (ps.mul_mul_conjTranspose_same P).nonneg
  rw [sq, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ, ← Matrix.mul_assoc Pᴴ, hp,
    Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc P (CFC.sqrt A),
    CFC.sqrt_mul_sqrt_self A pa.nonneg] at h
  have ht : P * A * Pᴴ ∈ arcOrbit I n := by
    have e : P * A * Pᴴ = (P * Pᴴ) * M * (P * Pᴴ) := by
      simp only [A, Matrix.mul_assoc]
    rw [e]
    exact (arcOrbit I n).mul_mem ((arcOrbit I n).mul_mem he hm) he
  rw [← h]
  exact orbit_sqrt ht (pa.mul_mul_conjTranspose_same P)

def Charts.root (u : Charts Z) (n : ℕ) (i : Fin 2) (s : ℝ) : Sq (Fin n → u.F) :=
  CFC.sqrt ((rect u.H n)ᴴ * atAnglePower (fcBlock Z n i) (-2*s) * rect u.H n)

theorem Charts.root_gram (u : Charts Z) (hz : ∀ i, IsQuantumState (Z i))
    (n : ℕ) (i : Fin 2) (s : ℝ) :
    (u.root n i s)ᴴ * u.root n i s =
      (rect u.H n)ᴴ * atAnglePower (fcBlock Z n i) (-2*s) * rect u.H n := by
  have h := (orbit_angle_power (arcOrbit_tensor (Z i) n) (fcBlock_state hz n i).1 (-2*s)).2
  have a := h.conjTranspose_mul_mul_same (rect u.H n)
  rw [Charts.root, (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq,
    CFC.sqrt_mul_sqrt_self _ a.nonneg]

theorem Charts.root_orbit (u : Charts Z) (hz : ∀ i, IsQuantumState (Z i))
    (n : ℕ) (i : Fin 2) (s : ℝ) :
    rect u.H n * u.root n i s * (rect u.H n)ᴴ ∈ arcOrbit I n := by
  obtain ⟨hm,ha⟩ := orbit_angle_power (arcOrbit_tensor (Z i) n) (fcBlock_state hz n i).1 (-2*s)
  refine orbit_compressed_root (rect_isometry u.hi n) ?_ hm ha
  rw [rect_star, rect_mul]
  exact arcOrbit_tensor (u.H * u.Hᴴ) n

end WordFixed
#print axioms WordFixed.orbit_angle_power
#print axioms WordFixed.orbit_compressed_root
#print axioms WordFixed.Charts.root
#print axioms WordFixed.Charts.root_gram
#print axioms WordFixed.Charts.root_orbit
