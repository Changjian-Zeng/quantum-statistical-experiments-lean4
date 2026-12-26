import PinDiffAttach
import PinDiffSlope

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

theorem DiffCore.transport [Finite L] (hw : OpenPowers w) (hy : (Y.val none).trace.re = 1)
    (g : DiffCore Y) : DiffTransport w Y := by
  obtain ⟨d,hd,p⟩ := diff_spectrum Y
  obtain ⟨C,c,hc⟩ := diff_large hw d
  refine ⟨C,c,fun η hη hη1 => ?_⟩
  obtain ⟨δ,hδ,d1,small⟩ := diff_fine hw hη
  let r := η/4
  have hr : 0 < r := by unfold r; positivity
  have r1 : r < 1/4 := by unfold r; linarith
  obtain ⟨ε,ep,f⟩ := g r δ hr hδ
  refine ⟨ε,ep,?_⟩
  filter_upwards [f,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (log 2/δ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-log r))] with n k n1 n2
  intro σ hs le
  have nn := Nat.cast_nonneg (α:=ℝ) n
  have hlog : log 2 ≤ δ*n := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp n1
  have hn : exp (-(n:ℝ)) ≤ r := by
    rw [← Real.le_log_iff_exp_le hr]
    exact neg_le.mp n2
  let A := tensorPowerMat (Y.val none) n
  let X := fun i => tensorPowerMat (Y.val (some i)) n
  have ha := tensorPowerMat_isQuantumState (diff_state Y hy) n
  obtain ⟨E,fE,K,out,tr,col,test⟩ := k σ hs le
  obtain ⟨D,fD,S,a,b,low,high,ss,v⟩ := diff_success X (fun i => tensorPowerMat_posDef (Y.hp _) n)
    hs ha (tensorPowerMat_posDef (Y.hp _) n) hr r1 hlog K out tr col test
  let z : ℝ≥0 := ⟨1 - (diffApply S σ).trace.re,hr.le.trans low⟩
  have hz : 0 < z := NNReal.coe_pos.mp (hr.trans_le low)
  have zη : (z:ℝ) ≤ η := high.trans (by unfold r; linarith)
  obtain ⟨J,fJ,F,eq,act⟩ := diff_failure S hs
    ((Matrix.PosSemidef.one.smul hr.le).nonneg.trans ss)
  have e : diffAdj (diffSum S F) 1 = 1 := by rw [diffSum_col,eq,add_sub_cancel]
  have ch : ∑ j, (diffSum S F j)ᴴ * diffSum S F j = 1 :=
    by simpa only [diffAdj,Matrix.mul_one] using e
  refine ⟨z,hz,zη,diffApply S σ,A-diffApply S σ,a,b,add_sub_cancel _ _,
    kraus_channel (diffSum S F) ch,?_,?_⟩
  · rw [kraus_channel_apply]
    change diffApply (diffSum S F) σ = _
    rw [diffSum_row,act]
    rfl
  intro i
  obtain ⟨V,m,u,l⟩ := v i
  obtain ⟨R,ih,lo,hi⟩ := (p n).2 i
  have fl : exp (-(n:ℝ)) • (1:Sq (Fin n → Y.D)) ≤ diffAdj F 1 := by
    rw [eq]
    exact (diff_id_le hn).trans ss
  have fh : diffAdj F 1 ≤ 1 := by
    rw [eq]
    exact sub_le_self _ (diffAdj_pos S Matrix.PosSemidef.one).nonneg
  have logz := (Real.le_log_iff_exp_le (NNReal.coe_pos.mpr hz)).mpr (hn.trans low)
  have big : 3*(d*n+d*n+n) ≤ |w i| * (log (z:ℝ)+C*n) := by
    have l1 := mul_le_mul_of_nonneg_right (hc i) nn
    have l2 := mul_le_mul_of_nonneg_left logz (abs_nonneg (w i))
    linarith only [l1,l2]
  rw [diff_flag_eq]
  apply diff_attach e m u l ih lo hi (p n).1 fl fh nn (mul_nonneg hd nn)
    hlog (mul_le_of_le_one_left nn d1) (mul_nonneg hη.le nn) (hw i).1 (hw i).2.2
  · intro pi
    have h1 := mul_le_mul_of_nonneg_right (small i) nn
    rw [abs_of_pos pi] at h1 big
    exact ⟨by linarith only [h1],big⟩
  · intro ni
    rwa [abs_of_neg ni] at big

theorem DiffCore.recovery [Finite L] (hw : OpenPowers w) (hy : (Y.val none).trace.re = 1)
    (g : DiffCore Y) : DiffRecovery w Y :=
  (g.transport hw hy).recovery hw

theorem DiffBandScaled.recovery [Finite L] (hw : OpenPowers w) (hy : (Y.val none).trace.re = 1)
    (g : DiffBandScaled Y) : DiffRecovery w Y :=
  g.core.recovery hw hy

theorem DiffBand.recovery [Finite L] (hw : OpenPowers w) (hy : (Y.val none).trace.re = 1)
    (g : DiffBand Y) : DiffRecovery w Y :=
  g.scaled.recovery hw hy

end PinnedRates
#print axioms PinnedRates.DiffCore.transport
#print axioms PinnedRates.DiffCore.recovery
#print axioms PinnedRates.DiffBandScaled.recovery
#print axioms PinnedRates.DiffBand.recovery
