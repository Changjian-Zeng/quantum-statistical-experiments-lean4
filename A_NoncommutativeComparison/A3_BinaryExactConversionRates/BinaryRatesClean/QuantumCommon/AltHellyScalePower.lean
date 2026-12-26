import QuantumCommon.AltHellyScale

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

theorem altMaximum_le_one (hx : ∀ i, IsQuantumState (X i)) (u : WinFace X) :
    altMaximum u ≤ 1 :=
  (Finset.sup'_le_iff _ _).mpr fun i _ =>
    binPadding_eigen_upper u.weakPos (winFace_full u hx).1.2 i

/-- For arbitrary powers the exponent in an upper bound on the sufficient
    scale depends only on the target weak state and the target block length. -/
theorem altScale_power_le (hx : ∀ i, IsQuantumState (X i)) (hy : (Y 0).PosSemidef) :
    ∃ M : ℕ, ∀ n m : ℕ, ∀ (u : WinFace (fun i => tensorPowerMat (X i) n))
      (v : WinFace (fun i => tensorPowerMat (Y i) m)), altScale u v ≤ (2:ℝ)^(M*m) := by
  obtain ⟨M,hM⟩ := winMoment_face (X := Y) hy
  refine ⟨M,fun n m u v => ?_⟩
  have hu := altMaximum_le_one (fun i => tensorPowerMat_isQuantumState (hx i) n) u
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v.weakPos.1.eigenvalues
  refine max_le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) ?_
  refine (div_le_div_of_nonneg_right hu (altMinimum_pos v).le).trans ?_
  rw [one_div, altMinimum, hj, pow_mul]
  exact hM m v j

theorem altScale_power (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i)) :
    ∃ M : ℕ, ∀ n m : ℕ, ∀ (u : WinFace (fun i => tensorPowerMat (X i) n))
      (v : WinFace (fun i => tensorPowerMat (Y i) m)),
      ∃ Ψ, WinMeets u v Ψ ((2:ℝ)^(M*m)) := by
  obtain ⟨M,hM⟩ := altScale_power_le hx (Y := Y) (hy 0).1
  refine ⟨M,fun n m u v => ?_⟩
  have hs (i) := tensorPowerMat_isQuantumState (hx i) n
  have ht (i) := tensorPowerMat_isQuantumState (hy i) m
  obtain ⟨C,hC⟩ := altDomain_nonempty hs ht u v
  obtain ⟨Ψ,_,ha,_⟩ := winSDP_iff.mp hC
  exact ⟨Ψ,altScale_each (hs 0).1 (ht 0).1 u v Ψ ha (hM n m u v)⟩

omit [DecidableEq I] [DecidableEq G] in
/-- Above the spectral ratio a single strictly positive margin works for all
    channels and every parameter, including the logarithmic value at zero. -/
theorem altScale_uniform_gap (u : WinFace X) (v : WinFace Y) {c : ℝ} (hc : altScale u v < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (Ψ : CPTPMap u.W v.W) (s : AltInterval),
      (altLine u v c s (choiOnPairs Ψ.toLinearMap) - δ • (1 : Sq u.W)).PosSemidef := by
  obtain ⟨hc',he⟩ := max_lt_iff.mp hc
  have hp := zero_lt_one.trans hc'
  have hy := inv_pos.mpr (mul_pos hp (altMinimum_pos v))
  have hi := one_div_lt_one_div_of_lt (altMaximum_pos u) ((div_lt_iff₀ (altMinimum_pos v)).mp he)
  simp only [one_div] at hi
  let d (s : ℝ) := winSlope (altMaximum u)⁻¹ s - winSlope (c * altMinimum v)⁻¹ s
  have hcont : Continuous d :=
    (winSlope_cont (inv_pos.mpr (altMaximum_pos u))).sub (winSlope_cont hy)
  obtain ⟨a,_,ha⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (show (-1:ℝ) ≤ 1 by norm_num)) hcont.continuousOn
  refine ⟨d a,sub_pos.mpr (winSlope_strict hy hi a),fun Ψ s => ?_⟩
  have hl : d a ≤ d s.val := ha s.property
  have hs : ((d s.val - d a) • (1 : Sq u.W)).PosSemidef :=
    PosSemidef.one.smul (sub_nonneg.mpr hl)
  rw [sub_smul] at hs
  have h := (altScale_gap u v Ψ hp s.val).add hs
  change (altPath u v c s.val (choiOnPairs Ψ.toLinearMap) - d s.val • (1 : Sq u.W) +
    (d s.val • (1 : Sq u.W) - d a • (1 : Sq u.W))).PosSemidef at h
  rw [sub_add_sub_cancel] at h
  exact h

end QuantumCommon
