import PinDiffTensor

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open AnchorRates Real Filter
open JointGrid (OpenPowers Packet Full blockChart)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 2000000

variable {L : Type} {w : L → ℝ} {X Y : Packet (Option L)}
    {n : ℕ} {s r t : ℝ}


open JointLift JointGrid
variable {I O E : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype E] {A B a b : ℝ} {T H : Sq I} {K : E → Matrix O I ℂ}

variable {D : Type} [Fintype D] {S V : E → Sq I} {F : D → Matrix Unit I ℂ}
    {u v l : ℝ}

theorem diff_attach (e : diffAdj (diffSum S F) 1 = 1)
    (eq : ∀ j, V j * H = H * S j) (row : diffApply V 1 ≤ exp (2*l) • (1:Sq I))
    (col : diffAdj V 1 ≤ exp (2*l) • (1:Sq I))
    {R : Sq I} (ih : R * H = 1)
    (lo : exp (-u) • (1:Sq I) ≤ Rᴴ * R) (hi : Rᴴ * R ≤ exp u • (1:Sq I))
    (dim : (Fintype.card I : ℝ) ≤ exp u)
    (lf : exp (-r) • (1:Sq I) ≤ diffAdj F 1) (hf : diffAdj F 1 ≤ 1)
    (hr : 0 ≤ r) (hu : 0 ≤ u) (lt : log 2 ≤ l) (lr : l ≤ r)
    (ht : 0 ≤ t) (hs : -1 < s) (hn : s ≠ 0)
    (cp : 0 < s → 4*l ≤ s*t ∧ 3*(u+u+r) ≤ s*v)
    (cn : s < 0 → 3*(u+u+r) ≤ -s*v) :
    DiffForm (kraus_channel (diffSum S F) (by simpa only [diffAdj,Matrix.mul_one] using e))
      H (fromBlocks H 0 0 (exp (-s*v/2) • (1:Sq Unit))) s t := by
  obtain ⟨W,f,x,y,z⟩ := diff_flag_bounds (t:=-s*v) ih lo hi dim lf hf hr hu
  have l0 := (log_nonneg (show (1:ℝ) ≤ 2 by norm_num)).trans lt
  rcases lt_or_gt_of_ne hn with neg|pos
  · have c := cn neg
    have up := row.trans (diff_id_le (exp_le_exp.mpr
      (show 2*l ≤ -s*v + (u+u+r) by linarith)))
    apply diff_raw (s:=s) (a:=-s*v-(u+u+r)) e (diffSum_change eq f) (diffSum_bound up x)
    · exact fun p => (neg.not_ge p.le).elim
    · intro _
      rw [diffSum_col]
      exact z.trans (le_add_of_nonneg_left (diffAdj_pos _ Matrix.PosSemidef.one).nonneg)
    · refine ⟨fun p => (neg.not_ge p.le).elim,fun _ => ?_⟩
      have b := mul_nonneg (show 0 ≤ s+1 by linarith) (show 0 ≤ u+u+r by linarith)
      linarith only [b,c,mul_nonpos_of_nonpos_of_nonneg neg.le ht]
  · obtain ⟨c,a⟩ := cp pos
    have up := x.trans (diff_id_le (exp_le_exp.mpr
      (show -s*v + (u+u+r) ≤ 2*l by linarith)))
    have d := y.trans (diff_id_le (exp_le_exp.mpr
      (show -s*v + (u+u+r) ≤ 2*l by linarith)))
    have re := (diffSum_bound row up).trans (diff_id_le (exp_le_exp.mpr
      (show 2*l ≤ 4*l by linarith)))
    apply diff_raw (s:=s) (a:=4*l) e (diffSum_change eq f) re
    · intro _
      rw [diffSum_col]
      refine (add_le_add col d).trans ?_
      rw [← add_smul]
      apply diff_id_le
      rw [← two_mul,show 4*l = log 2 + 2*l + (2*l-log 2) by ring]
      have h := exp_le_exp.mpr (show log 2 + 2*l ≤ log 2 + 2*l + (2*l-log 2) by linarith)
      rwa [exp_add,exp_log (by norm_num : (0:ℝ)<2)] at h
    · exact fun n => (pos.not_ge n.le).elim
    · exact ⟨fun _ => by linarith,fun n => (pos.not_ge n.le).elim⟩

theorem diff_large [Finite L] (hw : OpenPowers w) (d : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, 3*(d+d+1) ≤ |w i| * (C-1) := by
  have f (i : L) : ∀ᶠ c : ℝ in atTop, 3*(d+d+1) ≤ |w i| * (c-1) := by
    filter_upwards [eventually_ge_atTop (3*(d+d+1)/|w i|+1)] with c h
    rw [mul_comm |w i|,← div_le_iff₀ (abs_pos.mpr (hw i).2.2)]
    linarith
  exact ((eventually_ge_atTop 0).and (eventually_all.mpr f)).exists

theorem diff_fine [Finite L] (hw : OpenPowers w) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ i, 4*δ ≤ |w i| * η := by
  have f (i : L) : ∀ᶠ d : ℝ in atTop, 4*d⁻¹ ≤ |w i| * η := by
    filter_upwards [eventually_ge_atTop (4/(|w i| * η)),eventually_gt_atTop (0:ℝ)] with d h p
    rw [← div_eq_mul_inv,div_le_iff₀ p,mul_comm (|w i| * η)]
    exact (div_le_iff₀ (mul_pos (abs_pos.mpr (hw i).2.2) hη)).mp h
  obtain ⟨d,p,g⟩ := ((eventually_ge_atTop (1:ℝ)).and (eventually_all.mpr f)).exists
  exact ⟨d⁻¹,inv_pos.mpr (zero_lt_one.trans_le p),inv_le_one_of_one_le₀ p,g⟩

theorem diff_flag_eq {z : ℝ≥0} (hz : 0 < z) (i : L) :
    (diffFlag w hz t).val (some i) = exp (-w i * (log z+t) / 2) • (1:Sq Unit) := by
  change exp (-w i * log z / 2) • (exp (-w i * t / 2) • (1:Sq Unit)) = _
  rw [smul_smul,← exp_add,mul_add,add_div]

end PinnedRates
#print axioms PinnedRates.diff_attach
#print axioms PinnedRates.diff_large
#print axioms PinnedRates.diff_fine
#print axioms PinnedRates.diff_flag_eq