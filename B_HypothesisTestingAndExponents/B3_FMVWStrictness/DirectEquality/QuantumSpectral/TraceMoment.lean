import QuantumSpectral.Moment
import QuantumSpectral.Weighted
import ZeroInterDuality.SpectralCalculus

/-! A fixed spectral resolution for the entire family of positive powers. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def spectralPiece (i : ι) : Mat ι := diagonal (Pi.single i 1)

private theorem spectralPieces (a : ι → ℝ) :
    diagonal (fun i => (a i : ℂ)) = synth a (spectralPiece : ι → Mat ι) := by
  ext i j
  simp only [synth, spectralPiece, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i = j
  · subst j
    simp [Pi.single_apply, mul_ite]
  · simp [Matrix.diagonal_apply_ne _ h]

private theorem spectralPiece_mul (i j : ι) :
    spectralPiece i * spectralPiece j = if i = j then spectralPiece i else 0 := by
  unfold spectralPiece
  rw [diagonal_mul_diagonal]
  split
  · subst j
    congr 1
    funext k
    simp [Pi.single_apply]
  · rename_i ne
    rw [← diagonal_zero]
    congr 1
    funext k
    by_cases h : k = i
    · subst k
      simp [Pi.single_eq_of_ne ne]
    · simp [Pi.single_eq_of_ne h]

private def supportPower (a t : ℝ) : ℝ := if 0 < a then a ^ t else 0

private theorem resolve {m : ℕ} {A : Mat (Fin m)} (ha : A.PosSemidef) :
    ∃ E : Blocks A, ∀ t : ℝ,
      matPosRpow A t = synth (fun i => supportPower (E.wt i) t) E.proj := by
  let H := ha.isHermitian
  let U : Mat (Fin m) := H.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := H.eigenvectorUnitary.property.1
  let P (i : Fin m) := U * spectralPiece i * Uᴴ
  have hm (i j : Fin m) : P i * P j = U * (spectralPiece i * spectralPiece j) * Uᴴ := by
    simp only [P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hu, Matrix.one_mul]
  have hp (i : Fin m) : Proj (P i) := by
    constructor
    · simp [P, spectralPiece, Matrix.mul_assoc]
    · simp [hm, spectralPiece_mul, show U * spectralPiece i * Uᴴ = P i from rfl]
  have op (i j : Fin m) (h : i ≠ j) : P i * P j = 0 := by
    simp [hm, spectralPiece_mul, h]
  have diag (a : Fin m → ℝ) :
      U * diagonal (fun i => (a i : ℂ)) * Uᴴ = synth a P := by
    rw [spectralPieces]
    simp only [synth, Finset.sum_mul, Finset.mul_sum, Matrix.mul_smul, Matrix.smul_mul, P]
  have eq : A = synth H.eigenvalues P := H.spectral_theorem.trans (diag H.eigenvalues)
  have uh : U * Uᴴ = 1 := H.eigenvectorUnitary.property.2
  have all (t : ℝ) : matPosRpow A t = synth (fun i => supportPower (H.eigenvalues i) t) P := by
    have hs : A = U * diagonal (fun i => (H.eigenvalues i : ℂ)) * Uᴴ := H.spectral_theorem
    rw [matPosRpow_eq_of_unitary_diag H hu uh H.eigenvalues hs t]
    unfold supportPower
    exact diag (fun i => if 0 < H.eigenvalues i then H.eigenvalues i ^ t else 0)
  exact ⟨⟨m, H.eigenvalues, P, ha.eigenvalues_nonneg, hp, op, eq⟩, all⟩

private theorem atom_trace {a b w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ w) (t : ℝ) :
    atomValue t (a*w) (b*w) = supportPower a t * (supportPower b (1-t) * w) := by
  rcases hw.eq_or_lt with e | pw
  · subst w; simp [atomValue]
  rcases ha.eq_or_lt with e | pa
  · subst a; simp [atomValue, supportPower]
  rcases hb.eq_or_lt with e | pb
  · subst b; simp [atomValue, supportPower]
  have law : t * Real.log (a*w) + (1-t) * Real.log (b*w) =
      Real.log a * t + (Real.log b * (1-t) + Real.log w) := by
    rw [Real.log_mul pa.ne' pw.ne', Real.log_mul pb.ne' pw.ne']
    ring
  simp only [atomValue, supportPower, mul_pos pa pw, mul_pos pb pw, pa, pb, and_self,
    ↓reduceIte, law, Real.exp_add, Real.exp_log pw, Real.rpow_def_of_pos pa, Real.rpow_def_of_pos pb]

theorem trace_moment {m : ℕ} {A B : Mat (Fin m)} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    ∃ (E : Blocks A) (F : Blocks B), ∀ t : ℝ, moment (leftMass E F) (rightMass E F) t =
      (matPosRpow A t * matPosRpow B (1-t)).trace.re := by
  obtain ⟨E, he⟩ := resolve ha
  obtain ⟨F, hf⟩ := resolve hb
  refine ⟨E, F, fun t => ?_⟩
  rw [he, hf, synth_trace, moment, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [trace_mul_comm, synth_trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [trace_mul_comm (F.proj j) (E.proj i)]
  exact atom_trace (E.nn i) (F.nn j) (weight_nn E F (i,j)) t

end QuantumSpectral
