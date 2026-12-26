import QuantumCommon.FcOneAnchor

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G U : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype U] [DecidableEq U] {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}
  {a b t : ℝ} {n m j : ℕ} {J : Finset (Fin 2)}

/-- Half of each one-sided detection effect forms the private part of
one three-outcome measurement. -/
theorem fcSample_read (hx : ∀ i, IsQuantumState (X i)) :
    Exact X (ternary ((1+binMiss (X 0) (X 1))/2) ((1+binMiss (X 1) (X 0))/2)) := by
  let P := binFlagProj (X 0)
  let Q := binFlagProj (X 1)
  let c := (1/2:ℂ)
  let E : Fin 3 → Sq I := ![c • (1-Q), c • (Q+P), c • (1-P)]
  have hc : 0 ≤ c := by
    rw [show c = ((1/2:ℝ):ℂ) by simp [c]]
    exact_mod_cast (show (0:ℝ) ≤ 1/2 by norm_num)
  have hP : BinaryEffect P := binFlagProj_effect _
  have hQ : BinaryEffect Q := binFlagProj_effect _
  have he (j : Fin 3) : (E j).PosSemidef := by
    fin_cases j
    · exact hQ.2.smul hc
    · exact (hQ.1.add hP.1).smul hc
    · exact hP.2.smul hc
  have hs : ∑ j, E j = 1 := by
    simp [E, Fin.sum_univ_succ, c]
    module
  obtain ⟨T,hT⟩ := QuantumErasure.channel_of_effects E he hs
  have h₀ : (Q * X 0).trace = (binMiss (X 0) (X 1) : ℂ) :=
    hQ.trace_real (hx 0)
  have h₁ : (P * X 1).trace = (binMiss (X 1) (X 0) : ℂ) :=
    hP.trace_real (hx 1)
  have hp : P * X 0 = X 0 := binFlagProj_fix _
  have hq : Q * X 1 = X 1 := binFlagProj_fix _
  refine ⟨T,fun i => ?_⟩
  rw [hT]
  fin_cases i <;> change diagonal _ = diagonal _ <;> congr 1 <;> funext j <;>
    fin_cases j <;> simp [E,c,Matrix.sub_mul,Matrix.add_mul,
      trace_add,trace_sub,h₀,h₁,hp,hq,(hx 0).2,(hx 1).2] <;> ring

/-- Random thinning equalizes the two miss probabilities. -/
theorem fcSample_detect (hx : ∀ i, IsQuantumState (X i))
    (h₀ : ¬ LinearMap.range (X 0).mulVecLin ≤ LinearMap.range (X 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (X 1).mulVecLin ≤ LinearMap.range (X 0).mulVecLin) :
    ∃ a : ℝ, 0 < a ∧ Exact X (ternary (exp (-a)) (exp (-a))) := by
  let u := (1 + binMiss (X 0) (X 1))/2
  let v := (1 + binMiss (X 1) (X 0))/2
  have hu : 0 ≤ u := by unfold u; linarith [(binMiss_data (Z := X 1) (hx 0)).2.2.2.1]
  have hv : 0 ≤ v := by unfold v; linarith [(binMiss_data (Z := X 0) (hx 1)).2.2.2.1]
  have hu' : u < 1 := by unfold u; linarith [binMiss_lt (hx 0) h₀]
  have hv' : v < 1 := by unfold v; linarith [binMiss_lt (hx 1) h₁]
  obtain ⟨a,ha,hm⟩ := fcSample_rate (hu.trans (le_max_left u v)) (max_lt hu' hv')
  have he : exp (-a) ∈ Set.Icc (0:ℝ) 1 := ⟨(exp_pos _).le,exp_le_one_iff.mpr (by linarith)⟩
  exact ⟨a,ha,exact_trans (fcSample_read hx) (ternary_mono ⟨hu,hu'.le⟩ ⟨hv,hv'.le⟩
    he he ((le_max_left _ _).trans hm) ((le_max_right _ _).trans hm))⟩

/-- Keep the first register coherently when the readout is inconclusive. -/
theorem fcSample_control (hx : ∀ i, IsQuantumState (X i)) (p : ℝ) :
    Exact (fun i => X i ⊗ₖ ternary p p i) (fcRows X (fun _ => p)) := by
  obtain ⟨T,hT⟩ := mean_push_channel (fcLeft I (Fin 2)) fcLeft_iso
  let R (i : Fin 2) := fcRight I (Fin 2) * letterState i * (fcRight I (Fin 2))ᴴ
  have hr (i) : IsQuantumState (R i) :=
    fcEmbed_state (V := fcRight I (Fin 2)) fcRight_iso (letter_state i)
  obtain ⟨U,hU⟩ := constant_state_channel I _ (hr 0)
  obtain ⟨V,hV⟩ := constant_state_channel I _ (hr 1)
  obtain ⟨L,hL⟩ := controlled_channel ![U,T,V]
  let w : Fin 2 → Fin 3 → ℝ := ![![1-p,p,0],![0,p,1-p]]
  have he (i : Fin 2) : ternary p p i = diagLaw (w i) := by
    fin_cases i <;> change diagonal _ = diagonal _ <;> congr 1 <;> funext j <;>
      fin_cases j <;> simp [w]
  refine ⟨L,fun i => ?_⟩
  dsimp only
  rw [he,hL,fcRows_split]
  fin_cases i <;> simp [Fin.sum_univ_succ,w,hT,hU,hV,(hx 0).2,(hx 1).2,R,add_comm] <;>
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] <;> simp

end QuantumCommon
