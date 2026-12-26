import WeakLocal
import QuantumCommon.PerfectBridge

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1500000

variable {G D : Type} [Fintype G] [DecidableEq G] [Fintype D] [DecidableEq D]
  {ρ σ H : Sq G} {R S F : Sq D}

def gainMap (H : Sq G) (S F : Sq D) : Sq G →ₗ[ℂ] Sq D where
  toFun A := A.trace • S + (H * A).trace • F
  map_add' := by
    intro A B
    simp only [Matrix.mul_add, trace_add, add_smul]
    abel
  map_smul' := by
    intro z A
    simp only [RingHom.id_apply, Matrix.mul_smul, trace_smul, smul_add, smul_eq_mul, mul_smul]

omit [Fintype D] [DecidableEq D] in
theorem gain_choi (H : Sq G) (S F : Sq D) :
    choiOnPairs (gainMap H S F) = (1 : Sq G) ⊗ₖ S + Hᵀ ⊗ₖ F := by
  have t (A : Sq G) (a b : G) : (A * Matrix.single a b 1).trace = A b a := by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and, mul_ite]
  have u (a b : G) : (Matrix.single a b (1 : ℂ)).trace = (1 : Sq G) a b := by
    simpa only [Matrix.one_mul, Matrix.one_apply, eq_comm] using t (1 : Sq G) a b
  ext ⟨a,i⟩ ⟨b,j⟩
  simp [choiOnPairs, gainMap, u, t]

theorem gain_exact (hr : IsQuantumState ρ) (hs : IsQuantumState σ)
    (ht : S.trace = 1) (hf : F.trace = 0)
    (hu : (H * ρ).trace = 1) (hz : (H * σ).trace = 0)
    (hp : ((1 : Sq G) ⊗ₖ S + Hᵀ ⊗ₖ F).PosSemidef) :
    Exact (binaryRows ρ σ) (binaryRows (S + F) S) := by
  apply (exact_iff_choi_rows _ _).mpr
  refine ⟨gainMap H S F, ?_, by rw [gain_choi]; exact hp, ?_⟩
  · intro A
    change (A.trace • S + (H * A).trace • F).trace = A.trace
    rw [trace_add, trace_smul, trace_smul, ht, hf, smul_zero, add_zero, smul_eq_mul, mul_one]
  · intro i
    fin_cases i
    · change ρ.trace • S + (H * ρ).trace • F = S + F
      rw [hr.2, hu, one_smul, one_smul]
    · change σ.trace • S + (H * σ).trace • F = S
      rw [hs.2, hz, one_smul, zero_smul, add_zero]

theorem gain_near (hh : H.IsHermitian) (hf : F.IsHermitian) (hp : S.PosDef) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ γ ∈ Set.Ioc (0 : ℝ) a,
      ((1 : Sq G) ⊗ₖ S + Hᵀ ⊗ₖ (γ • F)).PosSemidef := by
  let Q := (1 : Sq G) ⊗ₖ S
  let P := Hᵀ ⊗ₖ F
  have q : Q.PosDef := Matrix.PosDef.one.kronecker hp
  have p : P.IsHermitian := by
    unfold P
    rw [Matrix.IsHermitian, conjTranspose_kronecker,
      conjTranspose_transpose_eq_transpose_conjTranspose, hh.eq, hf.eq]
  have c : Continuous (fun γ : ℝ => Q + γ • P) :=
    (continuous_const (y := Q)).add (continuous_id.smul (continuous_const (y := P)))
  have e : ∀ᶠ γ : ℝ in 𝓝 0, (Q + γ • P).PosSemidef := by
    have t : Tendsto (fun γ : ℝ => Q + γ • P) (𝓝 0) (𝓝 Q) := by
      simpa only [zero_smul, add_zero] using c.tendsto 0
    filter_upwards [t.eventually (near_definite q)] with γ hw
    exact (hw (q.1.add (p.smul (show IsSelfAdjoint γ by simp [IsSelfAdjoint])))).posSemidef
  obtain ⟨δ, hd, h⟩ := Metric.eventually_nhds_iff.mp e
  obtain ⟨a, ha, lt⟩ := exists_between (lt_min hd zero_lt_one)
  refine ⟨a, ha, lt_of_lt_of_le lt (min_le_right _ _), ?_⟩
  intro γ hg
  rw [kronecker_smul]
  apply h (y := γ)
  rw [Real.dist_eq, sub_zero, abs_of_pos hg.1]
  exact hg.2.trans_lt (lt.trans_le (min_le_left _ _))

theorem gain_target (hr : IsQuantumState ρ) (hs : IsQuantumState σ) (ne : ρ ≠ σ)
    (hR : IsQuantumState R) (hS : IsQuantumState S) (f : S.PosDef) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ γ ∈ Set.Ioc (0 : ℝ) a,
      Exact (binaryRows ρ σ) (binaryRows (γ • R + (1-γ) • S) S) := by
  obtain ⟨H, _, hh, hz, hu⟩ := weak_probe hr hs ne
  obtain ⟨a, ha, lt, hp⟩ := gain_near (hh ρ) (hR.1.1.sub hS.1.1) f
  refine ⟨a, ha, lt, ?_⟩
  intro γ hg
  have hf : (γ • (R - S)).trace = 0 := by
    rw [trace_smul, trace_sub, hR.2, hS.2, sub_self, smul_zero]
  have e : γ • R + (1-γ) • S = S + γ • (R-S) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [e]
  exact gain_exact hr hs hS.2 hf (hu.self_of_nhds hr) (hz ρ) (hp γ hg)

theorem gain_definite (hr : IsQuantumState ρ) (hs : IsQuantumState σ) (ne : ρ ≠ σ)
    (f : σ.PosDef) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ γ ∈ Set.Ioc (0 : ℝ) a,
      Exact (binaryRows ρ σ)
        (binaryRows (γ • (ρ ⊗ₖ ρ) + (1-γ) • (σ ⊗ₖ σ)) (σ ⊗ₖ σ)) :=
  gain_target hr hs ne
    ⟨hr.1.kronecker hr.1, by rw [trace_kronecker, hr.2, one_mul]⟩
    ⟨hs.1.kronecker hs.1, by rw [trace_kronecker, hs.2, one_mul]⟩ (f.kronecker f)

end ArcRates
#print axioms ArcRates.gainMap
#print axioms ArcRates.gain_choi
#print axioms ArcRates.gain_exact
#print axioms ArcRates.gain_near
#print axioms ArcRates.gain_target
#print axioms ArcRates.gain_definite
