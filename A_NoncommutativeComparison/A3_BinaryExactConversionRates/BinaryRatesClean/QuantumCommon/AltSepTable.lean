import QuantumCommon.AltSepFloor

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Set
open scoped ComplexOrder

variable {I G J : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {K : Set ℝ}

set_option maxHeartbeats 1200000

/-- A finite list chosen from any dense family of anchored channels
    approximates the best margin uniformly on a compact scale set. -/
theorem altLevel_finite_approx (u : WinFace X) (v : WinFace Y)
    (hn : (altDomain u v).Nonempty) {D : J → altDomain u v} (hd : DenseRange D)
    (hk : IsCompact K) (hp : K ⊆ Ioi 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset J, ∀ c ∈ K, ∃ j ∈ S,
      AltLevel u v c (altMaxFloor u v c - ε) (D j).val := by
  let U (j : J) := {c : K | altMaxFloor u v c.val - ε < altFloor u v c.val (D j).val}
  have hpos (c : K) : 0 < c.val := hp c.property
  have hu (j : J) : IsOpen (U j) := isOpen_lt
    ((altMaxFloor_continuous u v continuous_subtype_val hpos).sub continuous_const)
    (altFloor_continuous u v continuous_subtype_val continuous_const hpos)
  have hs : (univ : Set K) ⊆ ⋃ j, U j := by
    intro c _
    obtain ⟨C, h⟩ := (altMaxFloor_best u v hn (hpos c) _).mpr le_rfl
    obtain ⟨hC, he⟩ := (altLevel_floor_iff u v (hpos c) _ C).mp h
    have hf : Continuous fun A : altDomain u v => altFloor u v c.val A.val :=
      altFloor_continuous u v continuous_const continuous_subtype_val (fun _ => hpos c)
    have hev : altMaxFloor u v c.val - ε < altFloor u v c.val C :=
      (sub_lt_self _ hε).trans_le he
    obtain ⟨j, hj⟩ := hd.exists_mem_open
      (isOpen_lt (continuous_const (y := altMaxFloor u v c.val - ε)) hf) ⟨⟨C, hC⟩, hev⟩
    exact mem_iUnion.mpr ⟨j, hj⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover U hu hs
  refine ⟨S, fun c hc => ?_⟩
  obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.mp (hS (mem_univ (⟨c,hc⟩ : K)))
  exact ⟨j, hj, (altLevel_floor_iff u v (hp hc) _ _).mpr ⟨(D j).property, le_of_lt hj'⟩⟩

/-- Pointwise strict feasibility gives finitely many actual anchored channels
    and a single strictly positive rational margin. -/
theorem altLevel_finite_positive (u : WinFace X) (v : WinFace Y)
    {D : J → altDomain u v} (hd : DenseRange D)
    (hk : IsCompact K) (hp : K ⊆ Ioi 0)
    (h : ∀ c ∈ K, ∃ t : ℝ, 0 < t ∧ ∃ C, AltLevel u v c t C) :
    ∃ (S : Finset J) (r : ℚ), 0 < r ∧
      ∀ c ∈ K, ∃ j ∈ S, AltLevel u v c (r : ℝ) (D j).val := by
  rcases K.eq_empty_or_nonempty with he | hn
  · exact ⟨∅, 1, one_pos, by simp [he]⟩
  obtain ⟨d, hd', hm⟩ := hk.exists_isMinOn hn ((altMaxFloor_continuousOn u v).mono hp)
  obtain ⟨t, ht, C, hC⟩ := h d hd'
  have hne : (altDomain u v).Nonempty := ⟨C, hC.1⟩
  have hm' : 0 < altMaxFloor u v d :=
    ht.trans_le ((altMaxFloor_best u v hne (hp hd') t).mp ⟨C, hC⟩)
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn hm'
  obtain ⟨S, hS⟩ := altLevel_finite_approx u v hne hd hk hp (sub_pos.mpr hr')
  refine ⟨S, r, by exact_mod_cast hr, fun c hc => ?_⟩
  obtain ⟨j, hj, hh⟩ := hS c hc
  obtain ⟨he, hf⟩ := (altLevel_floor_iff u v (hp hc) _ _).mp hh
  refine ⟨j, hj, (altLevel_floor_iff u v (hp hc) _ _).mpr ⟨he, ?_⟩⟩
  have hi : altMaxFloor u v d ≤ altMaxFloor u v c := hm hc
  linarith only [hi, hf]

end QuantumCommon
