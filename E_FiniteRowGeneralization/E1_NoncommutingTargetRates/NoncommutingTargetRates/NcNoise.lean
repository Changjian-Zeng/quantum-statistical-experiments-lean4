import NcNoisePower

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
variable {m : ℕ} {U Q D : Type} [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    [Fintype D] [DecidableEq D] {γ ε : ℝ}

theorem noise_power_channel (m : ℕ) (Q : Type) [Fintype Q] [DecidableEq Q] (h : U)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) : QCert.channel (NoisePower m Q h γ) :=
  noise_lift_channel m _ (noise_channel Q h hg hg')

theorem noise_power_cptp (m : ℕ) (Q : Type) [Fintype Q] [DecidableEq Q] (h : U)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    ∃ Φ : CPTPMap (Space m (U ⊕ Q) Unit) (Space m (U ⊕ Q) Unit),
      ∀ A, Φ.apply A = NoisePower m Q h γ A := by
  obtain ⟨ht,hp⟩ := (channel_iff_choi _).mp (noise_power_channel m Q h hg hg')
  obtain ⟨Φ,_,hΦ⟩ := kraus_of_choi_psd _ ht hp
  exact ⟨Φ,hΦ⟩

theorem noise_power_apply (m : ℕ) (h : U) (γ : ℝ) (A : Sq (U ⊕ Q)) :
    NoisePower m Q h γ (ManySpace m Unit A) = ManySpace m Unit (NoiseMap Q h γ A) :=
  noise_lift_power m _ A

theorem noise_power_support (h : U) (γ : ℝ) (A : Sq (Space m (U ⊕ Q) Unit)) :
    ManySpace m Unit (FloorP U Q) * NoisePower m Q h γ A = NoisePower m Q h γ A :=
  noise_lift_support _ _ (noise_supported h γ) A

theorem noise_power_comp (m : ℕ) (Q : Type) [Fintype Q] [DecidableEq Q] (h : U) (γ : ℝ) :
    NoisePower m Q h γ =
      (ActionMap (FloorSuper m U Q Unit γ)).comp (NoiseLift m (NoisePull Q h)) := by
  have he : NoiseGrid m (FloorMap U Q γ) = FloorSuper m U Q Unit γ := by
    ext x y
    simp [Matrix.one_apply,Subsingleton.elim x.2 y.2]
  have hh := noise_lift_comp m (FloorMap U Q γ) (NoisePull Q h)
  rw [← he]
  exact hh

omit [DecidableEq Q] in
theorem noise_tensor_range (m : ℕ) (h : U) (hg : 0 < γ) (hg' : γ ≤ 1)
    {A : Sq (U ⊕ Q)} (ha : IsQuantumState A) :
    LinearMap.range (tensorPowerMat (NoiseMap Q h γ A) m).mulVecLin =
      LinearMap.range (tensorPowerMat (FloorP U Q) m).mulVecLin := by
  classical
  have he := noise_range h hg hg' ha
  exact le_antisymm (tensor_range_mono he.le _) (tensor_range_mono he.ge _)

theorem noise_space_state (m : ℕ) {A : Sq D} (ha : IsQuantumState A) :
    IsQuantumState (ManySpace m Unit A) := by
  refine ⟨(tensorPowerMat_isQuantumState ha m).1.kronecker PosSemidef.one,?_⟩
  rw [trace_kronecker,(tensorPowerMat_isQuantumState ha m).2,trace_one,
    Fintype.card_unit,Nat.cast_one,one_mul]

theorem noise_delta (h : U) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {A : Sq (U ⊕ Q)} {Ω : Sq (Space m (U ⊕ Q) Unit)}
    (ha : IsQuantumState A) (ho : IsQuantumState Ω) :
    let Z := ManySpace m Unit (NoiseMap Q h γ A) - NoisePower m Q h γ Ω
    ManySpace m Unit (FloorP U Q) * Z = Z ∧ Zᴴ = Z ∧ Z.trace = 0 := by
  have hv := noise_space_state m (noise_state h hg hg' ha)
  have hc := noise_power_channel m Q h hg hg'
  constructor
  · rw [Matrix.mul_sub,many_space_mul,noise_supported,noise_power_support]
  constructor
  · rw [conjTranspose_sub,hv.1.1.eq,(hc.1.1 _ ho.1).1.eq]
  · rw [trace_sub,hv.2,hc.1.2,ho.2,sub_self]

end NoncommutingTargetRates
