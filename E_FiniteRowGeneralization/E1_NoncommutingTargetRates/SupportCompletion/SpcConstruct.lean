import SpcLinear
import SpcAccuracy
import SpcGrowth
import SpcPairs
import SpcSideComplete

namespace SupportCompletion
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open Filter Topology Real
open scoped ENNReal

variable {I D T : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype T] [DecidableEq T] [Nonempty T] [Nonempty D]
  {X : T → Sq I} {Y : T → Sq D}

theorem repair_stage (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (P : T → Sq D) (hp : ∀ i, P i * P i = P i) (hY : ∀ i, P i * Y i = Y i)
    (σ : Sq D) {r δ : ℝ} (hr : 0 < r) (hd : 0 < δ) (L : ℝ) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      let m := ⌊r*n⌋₊
      let l := ⌊δ*m⌋₊
      let Z := mixedRows Y σ (1-e)
      plainBlocks X Z n m →
      ∃ C : CPTPMap ((Fin (2*Fintype.card T) → D) × (Fin n → I)) (Fin m → D),
      ∀ i, let Ω := C.apply (Tens (2*Fintype.card T) (Y i) ⊗ₖ Tens n (X i))
           RareProj (P i) m l * Ω = Ω ∧ SplitCost (Ω - Tens m (Z i)) (exp (-L*m)) := by
  obtain ⟨U,V,x,y,hs,hxy,hu,hv⟩ := side_pairs P Y hp hY
  let b := 2*Fintype.card T
  have hz (i : T) : IsQuantumState (Tens b (Y i)) := tensorPowerMat_isQuantumState (hy i) _
  obtain ⟨A,hA,ht⟩ := side_complete P _ hz U V x y hs hxy hu hv (|L|+10)
  obtain ⟨C,B,hC,hB,hw⟩ := linear_repair X hx P Y hp hY σ
  let q := δ/(Fintype.card T+1)
  let a := |A|+|L|+12
  have hq : 0 < q := by unfold q; positivity
  have hg := exp_error (A := a) hr hq (show 0 ≤ (Fintype.card T:ℝ)+1 by positivity) hC hB
  have hm : Tendsto (fun n : ℕ => ⌊r*n⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hr)
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ)<1)),hg] with e he he' hemb
  filter_upwards [hemb,hm.eventually ht,hm.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1]
    with n hg' ht' hm' hn
  let m := ⌊r*n⌋₊
  let l := ⌊δ*m⌋₊
  let Z := mixedRows Y σ (1-e)
  dsimp only
  intro hb
  obtain ⟨F,hf⟩ := hb
  obtain ⟨W,hw',hfix⟩ := hw n m ⌊q*m⌋₊ l hn (length_bound hd _ m) e
    (le_of_lt (show 0 < e from he)) he'.le F.toCPMap hf
  have hdist : ‖W-KCol F.toCPMap‖ ≤ exp (-a*m) := hw'.trans hg'
  have ha : 0 < a := by unfold a; positivity
  have hsmall : exp (-a*m) ≤ 1 := Real.exp_le_one_iff.mpr (by
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (by positivity))
  let E i := RareProj (P i) m l
  have hE (i : T) : E i * Tens m (P i) = Tens m (P i) :=
    rare_fix _ (fun _ => P i) l ∅ (by simp) (fun _ _ => hp i)
  have hef := bundle_effect F W hdist hsmall
  have hA' := exp_margin A (y := a) (by unfold a; linarith only [abs_nonneg L]) m hm'
  have hx' (i) : IsQuantumState (Tens n (X i)) := tensorPowerMat_isQuantumState (hx i) _
  obtain ⟨G,hG⟩ := ht' _ (fun i => Tens n (X i)) hx' (bundle W) E
    (hef.trans (by linarith only [hA',Real.exp_pos (-a*m)])) hfix hE
  refine ⟨G,fun i => ⟨(hG i).1,?_⟩⟩
  have hD := bundle_distance W (KCol F.toCPMap) _ (hx' i) hdist
    (column_limit (le_of_eq F.trace_preserving)) (Real.exp_pos _) hsmall
  rw [bundle_undo] at hD
  have hF : F.toCPMap.apply (Tens n (X i)) = Tens m (Z i) := hf i
  rw [hF] at hD
  have hs' := split_add (hG i).2 hD
  rw [sub_add_sub_cancel] at hs'
  apply split_mono hs'
  have hh : exp (-a*m) ≤ exp (-(|L|+10)*m) := by
    rw [Real.exp_le_exp]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold a
    linarith only [abs_nonneg A]
  have ha' := exp_margin L (y := |L|+10) le_rfl m hm'
  change _ + 8*exp (-a*m) ≤ exp (-L*m)
  linarith only [hh,ha',Real.exp_pos (-(|L|+10)*m)]

end SupportCompletion
