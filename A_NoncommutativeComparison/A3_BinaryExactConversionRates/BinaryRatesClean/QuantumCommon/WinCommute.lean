import QuantumCommon.WinCommuteCore
import QuantumCommon.WinCommuteAnchor
import QuantumCommon.WinCommuteChannel

/-! Cancellation of a returned auxiliary pair when the target anchor is pure.
    The input anchor may be mixed. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1400000

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W]
  [DecidableEq U] [DecidableEq V] [DecidableEq W]
  {A Z : Sq U} {B : Sq V} {L : Matrix V Unit ℂ} {D S : Sq W}

theorem winCommute_cancel (ha : IsQuantumState A) (hz : IsQuantumState Z)
    (hb : IsQuantumState B) (hl : Lᴴ * L = 1) (hd : IsQuantumState D)
    (hs : IsQuantumState S) (hne : D*S ≠ 0)
    (hc : D*binFlagProj S = binFlagProj S*D)
    (h : Exact (fun i => ![A,Z] i ⊗ₖ ![D,S] i) (fun i => ![B,L*Lᴴ] i ⊗ₖ ![D,S] i)) :
    Exact ![A,Z] ![B,L*Lᴴ] := by
  obtain ⟨T,hT⟩ := h
  obtain ⟨R,c,hr,hc',he,F,hf⟩ := winCommute_cut hd hne hc
  obtain ⟨hK,hL⟩ := winCommute_anchor hz hs hr hl hf T (hT 1)
  have hdom := winCommute_bound (B := B) ha hr hc' he T (hT 0)
  have htr : (T.apply (A ⊗ₖ R)).trace = 1 := by
    rw [T.apply_trace, trace_kronecker, ha.2, hr.2, one_mul]
  obtain ⟨M,hM,hM'⟩ := winCommute_fill (binChannel_drop V W) hb htr
    (winCommute_contraction V S) hK hdom
  obtain ⟨N,hN⟩ := constant_state_channel Unit R hr
  have hp : Exact (fun _ : Fin 2 => (1 : Sq Unit)) (fun _ => R) :=
    ⟨N, fun _ => by rw [hN]; simp⟩
  refine exact_trans (binOne_attach ![A,Z])
    (exact_trans (exact_kron (exact_id ![A,Z]) hp) ⟨M.comp T, ?_⟩)
  intro i
  rw [CPTPMap.comp_apply]
  fin_cases i
  · exact hM
  · exact hM'.trans hL

theorem winCommute_exact (ha : IsQuantumState A) (hz : IsQuantumState Z)
    (hb : IsQuantumState B) (hl : Lᴴ * L = 1) (hd : IsQuantumState D)
    (hs : IsQuantumState S) (hne : D*S ≠ 0) (hc : D*S = S*D)
    (h : Exact (fun i => ![A,Z] i ⊗ₖ ![D,S] i) (fun i => ![B,L*Lᴴ] i ⊗ₖ ![D,S] i)) :
    Exact ![A,Z] ![B,L*Lᴴ] :=
  winCommute_cancel ha hz hb hl hd hs hne (winCommute_proj hd.1 hc) h

theorem winCommute_faithful (ha : IsQuantumState A) (hz : IsQuantumState Z)
    (hb : IsQuantumState B) (hl : Lᴴ * L = 1) (hd : IsQuantumState D)
    (hs : IsQuantumState S) (hp : S.PosDef)
    (h : Exact (fun i => ![A,Z] i ⊗ₖ ![D,S] i) (fun i => ![B,L*Lᴴ] i ⊗ₖ ![D,S] i)) :
    Exact ![A,Z] ![B,L*Lᴴ] := by
  refine winCommute_cancel ha hz hb hl hd hs ?_ ?_ h
  · intro e
    have hD : D = 0 := by
      have h' := congrArg (fun M : Sq W => M * S⁻¹) e
      rwa [Matrix.mul_assoc, Matrix.mul_nonsing_inv S
        (S.isUnit_iff_isUnit_det.mp hp.isUnit), Matrix.mul_one, Matrix.zero_mul] at h'
    exact zero_ne_one (by simpa only [hD, trace_zero] using hd.2)
  · rw [winCommute_full hp, Matrix.mul_one, Matrix.one_mul]

end QuantumCommon
