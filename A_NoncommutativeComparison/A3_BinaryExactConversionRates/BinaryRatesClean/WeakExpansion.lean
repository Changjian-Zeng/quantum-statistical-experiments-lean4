import WeakAll
import QuantumCommon.BinChannelPost

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1700000

variable {G D : Type} [Fintype G] [DecidableEq G] [Fintype D] [DecidableEq D]
  {ρ σ A B : Sq G} {ε : ℝ}

def traceNear (A B : Sq G) (ε : ℝ) : Prop :=
  ∃ U V : Sq G, U.PosSemidef ∧ V.PosSemidef ∧ A-B = U-V ∧ U.trace.re+V.trace.re < ε

theorem traceNear_map (h : traceNear A B ε) (T : CPTPMap G D) :
    traceNear (T.apply A) (T.apply B) ε := by
  obtain ⟨U,V,hu,hv,e,l⟩ := h
  exact ⟨T.apply U,T.apply V,T.apply_posSemidef hu,T.apply_posSemidef hv,
    by rw [← T.apply_sub,e,T.apply_sub],by rw [T.apply_trace,T.apply_trace]; exact l⟩

theorem traceNear_dist [Nonempty G] (h : traceNear A B ε) : dist A B < ε := by
  obtain ⟨U,V,hu,hv,e,l⟩ := h
  have b (M : Sq G) (p : M.PosSemidef) : ‖M‖ ≤ M.trace.re := by
    have z : M ≤ (M.trace.re : ℂ) • (1:Sq G) :=
      (loewnerLE_iff_le _ _).mp (psd_le_trace_re_smul_one p)
    have t := CStarAlgebra.norm_le_norm_of_le_of_nonneg z p.nonneg
    rw [norm_smul,norm_one,mul_one,Complex.norm_real,
      Real.norm_of_nonneg (Complex.nonneg_iff.mp p.trace_nonneg).1] at t
    exact t
  rw [dist_eq_norm,e]
  exact (norm_sub_le U V).trans_lt ((add_le_add (b U hu) (b V hv)).trans_lt l)

omit [DecidableEq G] in
theorem traceNear_mix (hr : IsQuantumState ρ) (hs : IsQuantumState σ)
    {d : ℝ} (hd : 0 ≤ d) (h : 2*d < ε) : traceNear (firstMix ρ σ d) ρ ε := by
  refine ⟨d • σ,d • ρ,hs.1.smul hd,hr.1.smul hd,?_,?_⟩
  · rw [firstMix,sub_smul,one_smul]
    abel
  · rw [trace_smul,trace_smul,hr.2,hs.2,Complex.smul_re,Complex.one_re,smul_eq_mul,mul_one]
    rwa [← two_mul]

theorem retract_rows (hs : IsQuantumState σ) {V : Matrix D G ℂ} (hv : Vᴴ*V = 1) :
    ∃ T : CPTPMap D G, ∀ A : Sq G, T.apply (V*A*Vᴴ) = A := by
  have p : (1 - Vᴴ * Vᴴᴴ).PosSemidef := by
    rw [conjTranspose_conjTranspose,hv,sub_self]
    exact Matrix.PosSemidef.zero
  obtain ⟨T,h⟩ := binChannel_post_fill (CPTPMap.id G) p hs
  refine ⟨T,fun A => ?_⟩
  have e : Vᴴ * (V * A * Vᴴ) * Vᴴᴴ = A := by
    rw [conjTranspose_conjTranspose,← Matrix.mul_assoc,← Matrix.mul_assoc,hv,
      Matrix.one_mul,Matrix.mul_assoc,hv,Matrix.mul_one]
  rw [h,e,CPTPMap.id_apply,trace_mul_cycle V A Vᴴ,hv,Matrix.one_mul,sub_self,zero_smul,add_zero]

theorem corrects_lift (hr : IsQuantumState ρ) (hs : IsQuantumState σ)
    {d : ℝ} (hd : d ∈ Set.Ioo (0:ℝ) 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (J : Type) [Fintype J] [DecidableEq J] (V : Matrix J G ℂ),
      Vᴴ * V = 1 → ∀ A : Sq J, IsQuantumState A → traceNear A (V*ρ*Vᴴ) ε →
      Exact (binaryRows A (V*σ*Vᴴ)) (binaryRows (firstMix ρ σ d) σ) := by
  have : Nonempty G := by
    by_contra! z
    have t := hr.2
    simp [Matrix.trace] at t
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp (corrects_all hr hs d hd)
  refine ⟨ε,hε,?_⟩
  intro J _ _ V hv C hc e
  obtain ⟨T,t⟩ := retract_rows hs hv
  have s := traceNear_map e T
  rw [t] at s
  have u : Exact (binaryRows C (V*σ*Vᴴ)) (binaryRows (T.apply C) σ) := by
    refine ⟨T,fun i => ?_⟩
    fin_cases i
    · rfl
    · exact t σ
  exact exact_trans u (h (traceNear_dist s)
    ⟨T.apply_posSemidef hc.1,(T.apply_trace _).trans hc.2⟩)

end ArcRates
#print axioms ArcRates.traceNear
#print axioms ArcRates.traceNear_map
#print axioms ArcRates.traceNear_dist
#print axioms ArcRates.traceNear_mix
#print axioms ArcRates.retract_rows
#print axioms ArcRates.corrects_lift
