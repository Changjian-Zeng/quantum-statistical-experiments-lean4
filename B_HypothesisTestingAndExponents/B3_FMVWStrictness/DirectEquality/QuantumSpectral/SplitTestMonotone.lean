import QuantumSpectral.SplitTestEndpoint

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {d : ℕ} {G M T : Space d} {a r c : ℝ}


theorem split_power_le_one (pg : G.PosSemidef) (ub : G ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    matPosRpow G s ≤ 1 := by
  let U : Space d := pg.isHermitian.eigenvectorUnitary
  let ev := pg.isHermitian.eigenvalues
  have hu : Uᴴ * U = 1 := unitary_conjTranspose_mul pg.isHermitian.eigenvectorUnitary
  have hv : U * Uᴴ = 1 := unitary_mul_conjTranspose pg.isHermitian.eigenvectorUnitary
  have diag : G = U * diagonal (fun i => (ev i : ℂ)) * Uᴴ := isHermitian_spectral_eq pg.isHermitian
  have cap (i : Fin d) : ev i ≤ 1 := by
    have v := (Matrix.le_iff.mp ub).conjTranspose_mul_mul_same U
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,diag,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_assoc,hu,Matrix.mul_one] at v
    have e : 0 ≤ ((1 : Space d) - diagonal (fun j => (ev j : ℂ))) i i := v.diag_nonneg
    rw [Matrix.sub_apply,Matrix.one_apply_eq,diagonal_apply_eq,sub_nonneg] at e
    exact (Complex.le_def.mp e).1
  let x := fun i => if 0 < ev i then ev i ^ s else 0
  have dx (i) : x i ≤ 1 := by
    unfold x
    split
    · next h => exact Real.rpow_le_one h.le (cap i) hs
    · exact zero_le_one
  rw [matPosRpow_eq_of_unitary_diag pg.isHermitian hu hv ev diag s,Matrix.le_iff]
  have e : 1 - U * diagonal (fun i => (x i : ℂ)) * Uᴴ =
      U * diagonal (fun i => (1:ℂ) - (x i : ℂ)) * Uᴴ := by
    have p : diagonal (fun i => (1:ℂ) - (x i : ℂ)) = (1 : Space d) - diagonal (fun i => (x i : ℂ)) := by
      ext i j
      by_cases h : i = j
      · subst j; simp
      · simp [h]
    rw [p,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hv]
  rw [e]
  apply PosSemidef.mul_mul_conjTranspose_same
  apply PosSemidef.diagonal
  exact fun i => sub_nonneg.mpr (Complex.le_def.mpr ⟨dx i,rfl⟩)

theorem split_tilt_order (pg : G.PosSemidef) (pm : M.PosSemidef) (ub : G ≤ 1)
    {s t : ℝ} (hle : s ≤ t) :
    opNorm (tilt G M s) ≤ opNorm (tilt G M t) := by
  let D := matPosRpow G ((t-s)/2)
  have di : Dᴴ = D := (isPSD_matPosRpow pg.isHermitian _).1.eq
  have de : D * matPosRpow G (-t/2) = matPosRpow G (-s/2) := by
    unfold D
    rw [matPosRpow_mul_matPosRpow pg.isHermitian,show (t-s)/2 + -t/2 = -s/2 by ring]
  have ed : matPosRpow G (-t/2) * D = matPosRpow G (-s/2) := by
    unfold D
    rw [matPosRpow_mul_matPosRpow pg.isHermitian,show -t/2 + (t-s)/2 = -s/2 by ring]
  have ll : D * D ≤ 1 := by
    unfold D
    rw [matPosRpow_mul_matPosRpow pg.isHermitian,add_halves]
    exact split_power_le_one pg ub (sub_nonneg.mpr hle)
  have e : D * tilt G M t * D = tilt G M s := by
    unfold tilt
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,de,Matrix.mul_assoc _ (matPosRpow G (-t/2)),ed]
  let c := opNorm (tilt G M t)
  have pc := opNorm_nonneg (tilt G M t)
  apply (split_op_le (tilt_psd pg pm s) pc).mpr
  have cap : tilt G M t ≤ c • (1 : Space d) :=
    (split_op_le (tilt_psd pg pm t) pc).mp le_rfl
  have u := (Matrix.le_iff.mp cap).mul_mul_conjTranspose_same D
  rw [di,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,e,Matrix.smul_mul] at u
  refine (Matrix.le_iff.mpr u).trans ?_
  have v := (Matrix.le_iff.mp ll).smul pc
  rw [smul_sub] at v
  exact Matrix.le_iff.mpr v

theorem split_tilt_mono (pg : G.PosSemidef) (pm : M.PosSemidef) (ub : G ≤ 1)
    {h : ℝ} (hh : h ∈ Ioo (0:ℝ) 1) :
    opNorm (tilt G M h) ≤ opNorm (tilt G M 1) :=
  split_tilt_order pg pm ub hh.2.le

end QuantumSpectral
