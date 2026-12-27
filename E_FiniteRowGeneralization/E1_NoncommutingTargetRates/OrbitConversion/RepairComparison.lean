import AnchorRepair

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology CatalystCenterPetz
open scoped ENNReal

variable {h a b : ℕ} {X : Fin h → Sq (Fin a)} {Y : Fin h → Sq (Fin b)} {j : Fin h}

theorem anchored_near_map {P Q : (Fin h → Sq (Fin b)) → Prop}
    (h : NearbyBlocks Y j P) (f : ∀ Z, (∀ i, IsQuantumState (Z i)) → P Z → Q Z) :
    NearbyBlocks Y j Q := by
  intro ε hε
  obtain ⟨Z,⟨hz,hj,p⟩,d⟩ := h ε hε
  exact ⟨Z,⟨hz,hj,f Z hz p⟩,d⟩

theorem anchor_strict_near (hx : ∀ i, IsQuantumState (X i))
    (p : 1 < anchorRate X Y j) : NearbyBlocks Y j (StrictGain X) := by
  intro ε hε
  obtain ⟨Z,g⟩ := lt_iSup_iff.mp (p.trans_le (iInf_le _ (⟨ε,hε⟩ : Set.Ioi (0:ℝ))))
  exact ⟨Z,⟨Z.2.1.1,Z.2.1.2,(strict_gain_rate hx Z.2.1.1).mpr g⟩,Z.2.2⟩

theorem anchor_strict_consequences (hx : ∀ i, IsQuantumState (X i))
    (p : NearbyBlocks Y j (StrictGain X)) :
    NearbyBlocks Y j (fun Z => EqualBlocks X Z ∧ PreparedReturn X Z ∧ CoveredReturn X Z) := by
  apply anchored_near_map p
  rintro Z hz ⟨n,m,hn,hm,f⟩
  have e : EqualBlocks X Z := eventual_equal_of_gain hx hz hn hm f
  obtain ⟨k,hk,g⟩ := ((eventually_gt_atTop (0:ℕ)).and e).exists
  have u := prepared_return_of_equal hx hz hk g
  exact ⟨e,u,(covered_return_iff_prepared_return hx hz).mpr u⟩

/-- For any anchor, a rate strictly above one is sufficient for nearby
equal blocks and prepared return. Each conclusion implies a rate at least
one without the repair assumption. -/
theorem anchor_bounds (hx : ∀ i, IsQuantumState (X i)) (Y : Fin h → Sq (Fin b)) (j : Fin h) :
    (1 < anchorRate X Y j → NearbyBlocks Y j
      (fun Z => EqualBlocks X Z ∧ PreparedReturn X Z ∧ CoveredReturn X Z)) ∧
    (NearbyBlocks Y j (EqualBlocks X) → 1 ≤ anchorRate X Y j) ∧
    (NearbyBlocks Y j (CoveredReturn X) → 1 ≤ anchorRate X Y j) ∧
    (NearbyBlocks Y j (PreparedReturn X) → 1 ≤ anchorRate X Y j) := by
  refine ⟨fun p => anchor_strict_consequences hx (anchor_strict_near hx p),?_,?_,?_⟩
  · exact fun p => anchor_le_of_near hx (anchored_near_map p fun _ hz e =>
      fixed_overhead_at_least_one (overhead_of_equal hz e))
  · exact fun p => anchor_le_of_near hx (anchored_near_map p fun _ hz e =>
      fixed_overhead_at_least_one (covered_overhead hx hz e))
  · exact fun p => anchor_le_of_near hx (anchored_near_map p fun _ hz e =>
      fixed_overhead_at_least_one (prepared_overhead hx hz e))

/-- At the critical value the supplied row repair channels suffice. -/
theorem repair_comparison (hx : ∀ i, IsQuantumState (X i))
    (p : NearbyBlocks Y j (LocalRepair X Y j)) :
    (1 ≤ anchorRate X Y j ↔ NearbyBlocks Y j (StrictGain X)) ∧
    (1 ≤ anchorRate X Y j ↔ NearbyBlocks Y j (EqualBlocks X)) ∧
    (1 ≤ anchorRate X Y j ↔ NearbyBlocks Y j (PreparedReturn X)) ∧
    (1 ≤ anchorRate X Y j ↔ NearbyBlocks Y j (CoveredReturn X)) ∧
    (1 ≤ anchorRate X Y j ↔ NearbyBlocks Y j (AtLeastOne X)) ∧
    (1 ≤ anchorRate X Y j ↔ NearbyBlocks Y j (fun Z =>
      ∃ n, 0 < n ∧ reducedBlocks X Z n (n+1))) := by
  have g (h : 1 ≤ anchorRate X Y j) : NearbyBlocks Y j (StrictGain X) :=
    anchored_near_map p (fun _ _ => anchor_repair_gain hx h)
  have f (h : 1 ≤ anchorRate X Y j) := anchor_strict_consequences hx (g h)
  obtain ⟨_,le,lc,lp⟩ := anchor_bounds hx Y j
  have q : NearbyBlocks Y j (StrictGain X) → 1 ≤ anchorRate X Y j :=
    fun h => le (anchored_near_map (anchor_strict_consequences hx h) fun _ _ u => u.1)
  refine ⟨⟨g,q⟩,⟨fun h => anchored_near_map (f h) fun _ _ u => u.1,le⟩,
    ⟨fun h => anchored_near_map (f h) fun _ _ u => u.2.1,lp⟩,
    ⟨fun h => anchored_near_map (f h) fun _ _ u => u.2.2,lc⟩,
    ⟨fun h => anchored_near_map (f h) (fun _ hz u =>
      fixed_overhead_at_least_one (overhead_of_equal hz u.1)),anchor_le_of_near hx⟩,?_,?_⟩
  · intro h
    apply anchored_near_map (g h)
    intro Z hz u
    rw [← reduced_relation X Z,← strict_gain_one_step hx hz]
    exact u
  intro h
  apply q
  apply anchored_near_map h
  intro Z hz u
  rwa [strict_gain_one_step hx hz,reduced_relation X Z]

end QuantumCommon
