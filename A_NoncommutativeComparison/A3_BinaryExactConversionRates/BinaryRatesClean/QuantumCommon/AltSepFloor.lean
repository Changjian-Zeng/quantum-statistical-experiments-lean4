import QuantumCommon.AltSepJoint

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Set
open scoped ComplexOrder

variable {I G P : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} [TopologicalSpace P]

set_option maxHeartbeats 1200000

/-- The smallest unit-vector test value for one fixed matrix. -/
def altFloor (u : WinFace X) (v : WinFace Y) (c : ℝ) (C : Sq (u.W × v.W)) : ℝ :=
  sInf ((fun j => altValue (altLine u v c) j C) '' univ)

/-- The largest uniform margin over the anchored Choi matrices. -/
def altMaxFloor (u : WinFace X) (v : WinFace Y) (c : ℝ) : ℝ :=
  sSup (altFloor u v c '' altDomain u v)

omit [DecidableEq I] [DecidableEq G] in
theorem altFloor_continuous (u : WinFace X) (v : WinFace Y)
    {c : P → ℝ} {C : P → Sq (u.W × v.W)} (hc : Continuous c) (hC : Continuous C)
    (hp : ∀ t, 0 < c t) : Continuous fun t => altFloor u v (c t) (C t) := by
  apply isCompact_univ.continuous_sInf
    (f := fun t j => altValue (altLine u v (c t)) j (C t))
  exact altValue_joint u v (hc.comp continuous_fst) continuous_snd (hC.comp continuous_fst)
    (fun t => hp t.1)

theorem altMaxFloor_continuous (u : WinFace X) (v : WinFace Y)
    {c : P → ℝ} (hc : Continuous c) (hp : ∀ t, 0 < c t) :
    Continuous fun t => altMaxFloor u v (c t) := by
  apply (altDomain_compact u v).continuous_sSup (f := fun t => altFloor u v (c t))
  exact altFloor_continuous u v (hc.comp continuous_fst) continuous_snd (fun t => hp t.1)

theorem altMaxFloor_continuousOn (u : WinFace X) (v : WinFace Y) :
    ContinuousOn (altMaxFloor u v) (Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact altMaxFloor_continuous u v continuous_subtype_val (fun x => x.property)

theorem altLevel_floor_iff (u : WinFace X) (v : WinFace Y) {c : ℝ} (hc : 0 < c)
    (t : ℝ) (C : Sq (u.W × v.W)) :
    AltLevel u v c t C ↔ C ∈ altDomain u v ∧ t ≤ altFloor u v c C := by
  have h : Continuous (fun j => altValue (altLine u v c) j C) :=
    altValue_joint u v continuous_const continuous_id continuous_const (fun _ => hc)
  let : Nonempty AltInterval := ⟨⟨0, by constructor <;> norm_num⟩⟩
  obtain ⟨j, _, he, hm⟩ := isCompact_univ.exists_sInf_image_eq_and_le
    univ_nonempty h.continuousOn
  unfold AltLevel altFloor
  rw [he]
  apply and_congr_right
  intro hC
  rw [altValue_threshold_iff (altLine u v c) (fun z => altPath_hermitian u v c z.val hC)]
  exact ⟨fun hh => hh j, fun hh k => hh.trans (hm k (mem_univ _))⟩

/-- The continuous maximum agrees with the optimal feasible threshold. -/
theorem altMaxFloor_best (u : WinFace X) (v : WinFace Y)
    (hn : (altDomain u v).Nonempty) {c : ℝ} (hc : 0 < c) :
    AltBest u v c (altMaxFloor u v c) := by
  have h : Continuous (altFloor u v c) :=
    altFloor_continuous u v continuous_const continuous_id (fun _ => hc)
  obtain ⟨C, hC, he, hm⟩ := (altDomain_compact u v).exists_sSup_image_eq_and_ge hn h.continuousOn
  intro t
  unfold altMaxFloor
  rw [he]
  constructor
  · rintro ⟨D, hD⟩
    obtain ⟨hd, ht⟩ := (altLevel_floor_iff u v hc t D).mp hD
    exact ht.trans (hm D hd)
  · exact fun ht => ⟨C, (altLevel_floor_iff u v hc t C).mpr ⟨hC, ht⟩⟩

end QuantumCommon
