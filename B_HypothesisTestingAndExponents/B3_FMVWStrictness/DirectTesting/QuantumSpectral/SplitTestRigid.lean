import QuantumSpectral.SplitTestFactor
import QuantumSpectral.GroupsScale
import QuantumSpectral.TensorMomentNorm

/-! Projection loss and uniqueness of the supported factor. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {d : ℕ} {D G M T P V X Y : Space d} {h p : ℝ}


theorem split_column_mass (D : Space d) {U : Space d}
    (hu : U * Uᴴ = 1) (V : Space d) (j : Fin d) :
    ∑ i, splitKernel D U V i j = expectation (Dᴴ * D) (basisTest V j) := by
  unfold splitKernel expectation
  rw [← Complex.re_sum,← Matrix.trace_sum,← Finset.mul_sum,← Finset.sum_mul,
    ← Finset.mul_sum,basis_sum U hu,Matrix.mul_one,trace_mul_comm]

theorem split_compression_moment (hp : 1 ≤ p) (hD : D * Dᴴ ≤ 1)
    (hv : V * Vᴴ = 1) (x : Fin d → ℝ) (hx : ∀ j, 0 ≤ x j)
    (eq : Y * Yᴴ = V * diagonal (fun i => (x i : ℂ)) * Vᴴ) :
    schattenNormPow (D * Y) (2*p) ≤
      ∑ j, expectation (Dᴴ * D) (basisTest V j) * (x j ^ p) := by
  have hp0 := zero_lt_one.trans_le hp
  obtain ⟨U,hu,a⟩ := moment_basis (posSemidef_self_mul_conjTranspose (D * Y)) hp0
  have e : D * Y * (D*Y)ᴴ = D * (V * diagonal (fun i => (x i : ℂ)) * Vᴴ) * Dᴴ := by
    rw [← eq,Matrix.conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]
  rw [moment_schatten (D*Y) hp0,← a]
  simp only [← basis_read,e,split_kernel_mix]
  refine (Finset.sum_le_sum (fun i _ => split_jensen hp x (splitKernel D U V i) hx
    (split_kernel_pos D U V i) (split_kernel_row hD hu hv i))).trans_eq ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul,split_column_mass D hu]

theorem split_projector_moment (hp : 1 ≤ p) (ph : Pᴴ = P) (pq : P*P = P) (Y : Space d) :
    schattenNormPow (P * Y) (2*p) + schattenNormPow ((1 - P) * Y) (2*p) ≤
      schattenNormPow Y (2*p) := by
  let H := isPSD_mul_conjTranspose Y
  let V : Space d := H.1.eigenvectorUnitary
  let x := H.1.eigenvalues
  have hv : V * Vᴴ = 1 := unitary_mul_conjTranspose H.1.eigenvectorUnitary
  have hv' : Vᴴ * V = 1 := unitary_conjTranspose_mul H.1.eigenvectorUnitary
  have diag : Y * Yᴴ = V * diagonal (fun i => (x i : ℂ)) * Vᴴ := isHermitian_spectral_eq H.1
  have eh : (1-P)ᴴ = 1-P := by rw [conjTranspose_sub,conjTranspose_one,ph]
  have eq : (1-P)*(1-P) = 1-P := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,pq,sub_self,sub_zero]
  have pp : P.PosSemidef := by simpa only [ph,pq] using posSemidef_self_mul_conjTranspose P
  have ep : (1-P).PosSemidef := by
    have a := posSemidef_self_mul_conjTranspose (1-P)
    rwa [eh,eq] at a
  have lo : P * Pᴴ ≤ 1 := by rw [ph,pq]; exact Matrix.le_iff.mpr ep
  have hi : (1-P) * (1-P)ᴴ ≤ 1 := by rw [eh,eq]; exact sub_le_self _ pp.nonneg
  have l := split_compression_moment hp lo hv x H.eigenvalues_nonneg diag
  have r := split_compression_moment hp hi hv x H.eigenvalues_nonneg diag
  refine (add_le_add l r).trans_eq ?_
  rw [← Finset.sum_add_distrib,schattenNormPow_eq_of_unitary_diag Y hv' hv x
    H.eigenvalues_nonneg diag,show 2*p/2 = p by ring]
  apply Finset.sum_congr rfl
  intro j _
  rw [ph,pq,eh,eq,← add_mul]
  have mass : expectation P (basisTest V j) + expectation (1-P) (basisTest V j) = 1 := by
    unfold expectation
    rw [← Complex.add_re,← trace_add,← Matrix.add_mul,add_sub_cancel]
    change expectation 1 (basisTest V j) = _
    rw [basis_read V 1,Matrix.mul_one,hv',Matrix.one_apply_eq,Complex.one_re]
  rw [mass,one_mul]

theorem split_minimal_factor (pg : G.PosSemidef) (hp : 1 ≤ p)
    (rep : X = matPosRpow G (h/2) * Y) :
    let Z := matPosRpow G (-h/2) * X
    X = matPosRpow G (h/2) * Z ∧
    schattenNormPow Z (2*p) + schattenNormPow (Y - Z) (2*p) ≤ schattenNormPow Y (2*p) ∧
    (schattenNormPow Y (2*p) ≤ schattenNormPow Z (2*p) ↔ Y = Z) := by
  intro Z
  have canonical : Z = supportProj G * Y := by
    unfold Z
    rw [rep,← Matrix.mul_assoc,matPosRpow_mul_matPosRpow pg.isHermitian,
      show -h/2 + h/2 = 0 by ring]
    rfl
  have loss := split_projector_moment hp (supportProj_isHermitian pg.isHermitian).eq
    (supportProj_idem pg.isHermitian) Y
  rw [Matrix.sub_mul,Matrix.one_mul,← canonical] at loss
  refine ⟨?_,loss,?_⟩
  · rw [canonical,rep,← Matrix.mul_assoc,supportProj,matPosRpow_mul_matPosRpow pg.isHermitian,add_zero]
  constructor
  · intro le
    by_contra hne
    have nz : (Y-Z)*(Y-Z)ᴴ ≠ 0 := by
      intro e
      exact hne (sub_eq_zero.mp (self_mul_conjTranspose_eq_zero.mp e))
    have pos := power_trace_pos (posSemidef_self_mul_conjTranspose _) nz p
    rw [← moment_schatten _ (zero_lt_one.trans_le hp)] at pos
    linarith only [loss,pos,le]
  · intro e
    rw [e]

end QuantumSpectral
