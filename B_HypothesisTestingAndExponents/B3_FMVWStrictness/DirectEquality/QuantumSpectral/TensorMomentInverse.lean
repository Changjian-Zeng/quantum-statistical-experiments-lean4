import QuantumSpectral.TensorMomentEndLimit

/-! A lower norm bound and a bound on negative powers on the support. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {d : ℕ} {G M U : Space d} {h p c : ℝ}

theorem moment_diag_upper (hu : U * Uᴴ = 1) {x : Fin d → ℝ} (b : ∀ i, x i ≤ c) :
    U * diagonal (fun i => (x i : ℂ)) * Uᴴ ≤ c • (1 : Space d) := by
  let R := diagonal (fun i => (c:ℂ) - (x i : ℂ))
  have pos : R.PosSemidef := by
    apply PosSemidef.diagonal
    intro i
    exact sub_nonneg.mpr (Complex.le_def.mpr ⟨b i,rfl⟩)
  have e : R = c • (1 : Space d) - diagonal (fun i => (x i : ℂ)) := by
    ext i j
    by_cases hh : i = j
    · subst j; simp [R,Complex.real_smul]
    · simp [R,hh]
  have a := pos.mul_mul_conjTranspose_same U
  rw [e,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,
    Matrix.smul_mul,hu] at a
  exact Matrix.le_iff.mpr a

theorem moment_norm_lower (pa : G.PosSemidef) (hp : 0 < p) :
    opNorm G ≤ schattenNorm G p := by
  apply (split_op_le pa (schattenNorm_nonneg G p)).mpr
  let U : Space d := pa.isHermitian.eigenvectorUnitary
  let ev := pa.isHermitian.eigenvalues
  have hu : Uᴴ * U = 1 := unitary_conjTranspose_mul pa.isHermitian.eigenvectorUnitary
  have hv : U * Uᴴ = 1 := unitary_mul_conjTranspose pa.isHermitian.eigenvectorUnitary
  have hd : G = U * diagonal (fun i => (ev i : ℂ)) * Uᴴ := isHermitian_spectral_eq pa.isHermitian
  have e : (matPosRpow G p).trace.re = ∑ i, ev i ^ p := by
    rw [matPosRpow_eq_of_unitary_diag pa.isHermitian hu hv ev hd p,Matrix.trace_mul_comm,
      ← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.trace_diagonal,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    have ne : 0 ≤ ev i := pa.eigenvalues_nonneg i
    rw [Complex.ofReal_re]
    rcases ne.eq_or_lt with t|t
    · simp [← t,hp.ne']
    · simp [t]
  rw [moment_psd_norm pa hp,e]
  conv_lhs => rw [hd]
  refine moment_diag_upper hv ?_
  intro i
  have a : 0 ≤ ev i := pa.eigenvalues_nonneg i
  have l : ev i ^ p ≤ ∑ j, ev j ^ p := Finset.single_le_sum
    (f := fun j => ev j ^ p) (fun j _ => Real.rpow_nonneg (pa.eigenvalues_nonneg j) p)
    (Finset.mem_univ i)
  have z := Real.rpow_le_rpow (Real.rpow_nonneg a p) l (one_div_pos.mpr hp).le
  rwa [← Real.rpow_mul a,mul_one_div_cancel hp.ne',Real.rpow_one] at z

def supportScale (G : Space d) := max 1 (opNorm (matPosRpow G (-1)))

theorem supportScale_pos (G : Space d) : 0 < supportScale G :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem moment_inverse_upper (pg : G.PosSemidef) (hp : 0 ≤ p) :
    matPosRpow G (-p) ≤ (supportScale G ^ p) • (1 : Space d) := by
  let U : Space d := pg.isHermitian.eigenvectorUnitary
  let ev := pg.isHermitian.eigenvalues
  have hu : Uᴴ * U = 1 := unitary_conjTranspose_mul pg.isHermitian.eigenvectorUnitary
  have hv : U * Uᴴ = 1 := unitary_mul_conjTranspose pg.isHermitian.eigenvectorUnitary
  have hd : G = U * diagonal (fun i => (ev i : ℂ)) * Uᴴ := isHermitian_spectral_eq pg.isHermitian
  have pa : (matPosRpow G (-1)).PosSemidef := by
    have k := posSemidef_self_mul_conjTranspose (matPosRpow G ((-1:ℝ)/2))
    rwa [(isPSD_matPosRpow pg.isHermitian _).1.eq,
      matPosRpow_mul_matPosRpow pg.isHermitian,add_halves] at k
  have le := (split_op_le pa (supportScale_pos G).le).mp (le_max_right _ _)
  have bd := (Matrix.le_iff.mp le).conjTranspose_mul_mul_same U
  rw [matPosRpow_eq_of_unitary_diag pg.isHermitian hu hv ev hd,Matrix.mul_sub,Matrix.mul_smul,
    Matrix.mul_one,Matrix.sub_mul,Matrix.smul_mul,hu,← Matrix.mul_assoc,← Matrix.mul_assoc,
    hu,Matrix.one_mul,Matrix.mul_assoc,hu,Matrix.mul_one] at bd
  rw [matPosRpow_eq_of_unitary_diag pg.isHermitian hu hv ev hd]
  refine moment_diag_upper hv ?_
  intro i
  split
  · next hi =>
    have k := bd.diag_nonneg (i := i)
    rw [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_eq,Complex.real_smul,mul_one,
      diagonal_apply_eq,ite_eq_left hi,sub_nonneg] at k
    have e := Real.rpow_le_rpow (Real.rpow_pos_of_pos hi (-1)).le (Complex.le_def.mp k).1 hp
    rwa [← Real.rpow_mul hi.le,neg_one_mul] at e
  · exact Real.rpow_nonneg (supportScale_pos G).le p

end QuantumSpectral

#print axioms QuantumSpectral.moment_diag_upper
#print axioms QuantumSpectral.moment_norm_lower
#print axioms QuantumSpectral.supportScale
#print axioms QuantumSpectral.supportScale_pos
#print axioms QuantumSpectral.moment_inverse_upper
