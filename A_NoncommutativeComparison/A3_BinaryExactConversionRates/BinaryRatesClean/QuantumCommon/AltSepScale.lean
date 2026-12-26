import QuantumCommon.AltSepGrid

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Set Filter
open scoped ComplexOrder Topology

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

set_option maxHeartbeats 1000000

/-- A fixed grid remains a witness to failure in a neighborhood. -/
theorem altFails_nearby (u : WinFace X) (v : WinFace Y) {T : Finset ℚ} {c : ℝ}
    (hc : 0 < c) (h : AltFails u v c T) : ∀ᶠ d in 𝓝 c, AltFails u v d T := by
  obtain ⟨m, hm, q, z, w, hp⟩ := h
  obtain ⟨L, r, hL⟩ := (altPosDef_iff_rat_box hp.1).mp hp
  have hh := (altCheck_continuousOn u v q z w).continuousAt (isOpen_Ioi.mem_nhds hc)
  have he : ∀ᶠ d in 𝓝 c, altBoxCheck (altCheck u v d q z w) L r :=
    hh.eventually ((altBox_open L r).mem_nhds hL)
  filter_upwards [he] with d hd
  refine ⟨m, hm, q, z, w, ?_⟩
  exact (altPosDef_iff_rat_box (altSlack_hermitian _ _ _)).mpr ⟨L,r,hd⟩

/-- The feasible scales form a closed subset of the real line. -/
theorem altScale_closed (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (u : WinFace X) (v : WinFace Y) :
    IsClosed {c : ℝ | 1 ≤ c ∧ ∃ Ψ, WinMeets u v Ψ c} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro c hc
  rcases lt_or_ge c 1 with h | h
  · filter_upwards [gt_mem_nhds h] with d hd
    exact fun e => hd.not_ge e.1
  have hn : ¬ ∃ Ψ, WinMeets u v Ψ c := fun e => hc ⟨h,e⟩
  obtain ⟨N, hN, ha⟩ := (altFails_global hx hy u v h).mp hn
  filter_upwards [altFails_nearby u v (zero_lt_one.trans_le h) ha] with d hd
  exact fun e => (altFails_global hx hy u v e.1).mpr ⟨N,hN,hd⟩ e.2

/-- Failure is open relative to the allowed scales, including at one. -/
theorem altScale_failure_open (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (u : WinFace X) (v : WinFace Y) :
    IsOpen {c : Ici (1 : ℝ) | ¬ ∃ Ψ, WinMeets u v Ψ c.val} := by
  have h := ((altScale_closed hx hy u v).preimage
    (continuous_subtype_val (p := fun c : ℝ => c ∈ Ici 1))).isOpen_compl
  convert h using 1
  ext c
  exact ⟨fun hn e => hn e.2, fun hn e => hn ⟨c.property,e⟩⟩

/-- Whenever a feasible scale exists, the least one is attained. -/
theorem altScale_least (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (u : WinFace X) (v : WinFace Y) (hne : ∃ c : ℝ, 1 ≤ c ∧ ∃ Ψ, WinMeets u v Ψ c) :
    ∃ p, IsLeast {c : ℝ | 1 ≤ c ∧ ∃ Ψ, WinMeets u v Ψ c} p :=
  ⟨_, (altScale_closed hx hy u v).isLeast_csInf hne ⟨1, fun _ h => h.1⟩⟩

end QuantumCommon
