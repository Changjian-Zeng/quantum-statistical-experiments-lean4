import NcNoisePull

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
variable {m : ℕ} {U Q D : Type} [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    [Fintype D] [DecidableEq D] {γ ε : ℝ}

theorem noise_p_positive (U Q : Type) [Fintype U] [Fintype Q] [DecidableEq U] :
    (FloorP U Q).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (FloorP U Q)
  rwa [floor_p_adj,floor_p_idem] at h

theorem noise_q_positive (U Q : Type) [Fintype U] [Fintype Q]
    [DecidableEq U] [DecidableEq Q] :
    (1 - FloorP U Q).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (1 - FloorP U Q)
  rwa [conjTranspose_sub,conjTranspose_one,floor_p_adj,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one,floor_p_idem,sub_self,sub_zero] at h

theorem noise_single_positive (a : D) : (single a a (1:ℂ)).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (single a a (1:ℂ))
  rwa [conjTranspose_single,star_one,single_mul_single_same,mul_one] at h

theorem noise_pull_channel (Q : Type) [Fintype Q] [DecidableEq Q] (h : U) :
    QCert.channel (NoisePull Q h) := by
  refine (channel_iff_choi _).mpr ⟨noise_pull_trace h,?_⟩
  rw [noise_pull_choi]
  exact (vecProj_posSemidef _).add
    ((noise_q_positive U Q).kronecker (noise_single_positive _))

omit [DecidableEq Q] in
theorem noise_tau_state (U Q : Type) [Fintype U] [Fintype Q] [DecidableEq U]
    [Nonempty U] : IsQuantumState (FloorTau U Q) := by
  refine ⟨(noise_p_positive U Q).smul (by positivity),?_⟩
  rw [trace_smul,floor_p_trace,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,
    inv_mul_cancel₀ (by exact_mod_cast Fintype.card_pos.ne')]

scoped notation "NoiseMap" => (fun (Q : Type) {U : Type} [Fintype U] [Fintype Q]
    [DecidableEq U] (h : U) (γ : ℝ) =>
  LinearMap.comp (FloorMap U Q γ) (NoisePull Q h))

omit [DecidableEq Q] in
theorem noise_apply (h : U) (γ : ℝ) (A : Sq (U ⊕ Q)) :
    NoiseMap Q h γ A = FloorMap U Q γ (Inset Q (PullU h A)) := rfl

omit [DecidableEq Q] in
theorem noise_formula (h : U) (γ : ℝ) (A : Sq (U ⊕ Q)) :
    NoiseMap Q h γ A = (1-γ) • NoisePull Q h A + γ • A.trace • FloorTau U Q := by
  rw [LinearMap.comp_apply,floor_map_apply,noise_pull_trace]

omit [DecidableEq Q] in
theorem noise_trace (h : U) (γ : ℝ) (A : Sq (U ⊕ Q)) :
    (NoiseMap Q h γ A).trace = A.trace := by
  let _ : Nonempty U := ⟨h⟩
  rw [LinearMap.comp_apply,floor_map_trace,noise_pull_trace]

theorem noise_choi (Q : Type) [Fintype Q] [DecidableEq Q] (h : U) (γ : ℝ) :
    choiOnPairs (NoiseMap Q h γ) =
      (1-γ) • choiOnPairs (NoisePull Q h) +
        γ • ((1 : Sq (U ⊕ Q)) ⊗ₖ FloorTau U Q) := by
  rw [← reset_choi]
  ext ⟨a,x⟩ ⟨b,y⟩
  exact congrArg (fun B => B x y) (noise_formula h γ (single a b 1))

theorem noise_channel (Q : Type) [Fintype Q] [DecidableEq Q] (h : U)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) : QCert.channel (NoiseMap Q h γ) := by
  let _ : Nonempty U := ⟨h⟩
  refine (channel_iff_choi _).mpr ⟨noise_trace h γ,?_⟩
  rw [noise_choi]
  have hp := ((channel_iff_choi _).mp (noise_pull_channel Q h)).2
  exact (hp.smul (sub_nonneg.mpr hg')).add
    ((PosSemidef.one.kronecker (noise_tau_state U Q).1).smul hg)

omit [DecidableEq Q] in
theorem noise_supported (h : U) (γ : ℝ) (A : Sq (U ⊕ Q)) :
    FloorP U Q * NoiseMap Q h γ A = NoiseMap Q h γ A := by
  have ht : FloorP U Q * FloorTau U Q = FloorTau U Q := by
    rw [Matrix.mul_smul,floor_p_idem]
  rw [noise_formula,Matrix.mul_add,Matrix.mul_smul,noise_pull_supported,Matrix.mul_smul,
    Matrix.mul_smul,ht]

end NoncommutingTargetRates
