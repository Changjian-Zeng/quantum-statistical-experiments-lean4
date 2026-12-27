import NcNoiseChannel

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
variable {m : ℕ} {U Q D : Type} [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    [Fintype D] [DecidableEq D] {γ ε : ℝ}

theorem noise_state_norm {A : Sq D} (ha : IsQuantumState A) : ‖A‖ ≤ 1 := by
  rw [floor_norm_iff _ ha.1 zero_le_one,one_smul]
  exact Matrix.le_iff.mpr (psd_le_one_of_trace_re_le_one ha.1 (by rw [ha.2,Complex.one_re]))

omit [DecidableEq D] in
theorem noise_mix_state {A B : Sq D} (ha : IsQuantumState A) (hb : IsQuantumState B)
    (he : 0 ≤ ε) (he' : ε ≤ 1) : IsQuantumState ((1-ε) • A + ε • B) := by
  refine ⟨(ha.1.smul (sub_nonneg.mpr he')).add (hb.1.smul he),?_⟩
  rw [trace_add,trace_smul,trace_smul,ha.2,hb.2,← add_smul,sub_add_cancel,one_smul]

theorem noise_mix_dist {A B : Sq D} (ha : IsQuantumState A) (hb : IsQuantumState B)
    (he : 0 ≤ ε) : ‖(1-ε) • A + ε • B - A‖ ≤ 2 * ε := by
  have heq : (1-ε) • A + ε • B - A = ε • (B - A) := by module
  rw [heq,norm_smul,Real.norm_of_nonneg he,mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((norm_sub_le B A).trans ((add_le_add (noise_state_norm hb) (noise_state_norm ha)).trans
      one_add_one_eq_two.le)) he

theorem noise_state (h : U) (hg : 0 ≤ γ) (hg' : γ ≤ 1) {A : Sq (U ⊕ Q)}
    (ha : IsQuantumState A) : IsQuantumState (NoiseMap Q h γ A) :=
  ⟨(noise_channel Q h hg hg').1.1 A ha.1,(noise_trace h γ A).trans ha.2⟩

theorem noise_dominates (h : U) (hg' : γ ≤ 1) {A : Sq (U ⊕ Q)}
    (ha : IsQuantumState A) :
    (γ / Fintype.card U) • FloorP U Q ≤ NoiseMap Q h γ A := by
  have hh := ((noise_pull_channel Q h).1.1 A ha.1).smul (sub_nonneg.mpr hg')
  rw [noise_formula,ha.2,one_smul,div_eq_mul_inv,mul_smul]
  exact le_add_of_nonneg_left hh.nonneg

theorem noise_range (h : U) (hg : 0 < γ) (hg' : γ ≤ 1) {A : Sq (U ⊕ Q)}
    (ha : IsQuantumState A) :
    LinearMap.range (NoiseMap Q h γ A).mulVecLin =
      LinearMap.range (FloorP U Q).mulVecLin := by
  let _ : Nonempty U := ⟨h⟩
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨NoiseMap Q h γ A *ᵥ x,by rw [mulVecLin_apply,Matrix.mulVec_mulVec,
      noise_supported,mulVecLin_apply]⟩
  have ht : 0 < γ / (Fintype.card U:ℝ) := by positivity
  have hl := floor_order_convert ht (noise_dominates h hg' ha)
  apply range_le_of_scaled_bound (noise_p_positive U Q) (noise_state h hg.le hg' ha).1
    (t := Real.log ((γ / (Fintype.card U:ℝ))⁻¹))
  rw [Real.exp_log (inv_pos.mpr ht),Complex.coe_smul]
  exact Matrix.le_iff.mp hl

theorem noise_mixed {T : Type} (h : U) (hg : 0 < γ) (hg' : γ ≤ 1)
    (he : 0 ≤ ε) (he' : ε ≤ 1)
    {Y : T → Sq (U ⊕ Q)} {σ : Sq (U ⊕ Q)} {i : T}
    (hy : IsQuantumState (Y i)) (hs : IsQuantumState σ)
    (hr : LinearMap.range (Y i).mulVecLin = LinearMap.range (FloorP U Q).mulVecLin) :
    let V := NoiseMap Q h γ (mixedRows Y σ (1-ε) i)
    IsQuantumState V ∧ LinearMap.range V.mulVecLin = LinearMap.range (Y i).mulVecLin ∧
      ‖V - Y i‖ ≤ 2*ε + 2*γ := by
  let _ : Nonempty U := ⟨h⟩
  have hx : IsQuantumState (mixedRows Y σ (1-ε) i) := by
    unfold mixedRows
    rw [sub_sub_cancel]
    exact noise_mix_state hy hs he he'
  refine ⟨noise_state h hg.le hg' hx,(noise_range h hg hg' hx).trans hr.symm,?_⟩
  have hy' : NoisePull Q h (Y i) = Y i := noise_pull_fixed h hy.1.1.eq
    (many_fixed_of_range (floor_p_idem U Q) hr.le)
  have h₀ : IsQuantumState (NoisePull Q h σ) :=
    ⟨(noise_pull_channel Q h).1.1 σ hs.1,(noise_pull_trace h σ).trans hs.2⟩
  have h₁ : IsQuantumState (NoisePull Q h (mixedRows Y σ (1-ε) i)) :=
    ⟨(noise_pull_channel Q h).1.1 _ hx.1,(noise_pull_trace h _).trans hx.2⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (NoisePull Q h (mixedRows Y σ (1-ε) i)) _).trans ?_
  rw [add_comm (2*ε)]
  refine add_le_add ?_ ?_
  · rw [noise_formula,hx.2,one_smul]
    exact noise_mix_dist h₁ (noise_tau_state U Q) hg.le
  · unfold mixedRows
    rw [sub_sub_cancel,map_add,LinearMap.map_smul_of_tower,LinearMap.map_smul_of_tower,hy']
    exact noise_mix_dist hy h₀ he

end NoncommutingTargetRates
