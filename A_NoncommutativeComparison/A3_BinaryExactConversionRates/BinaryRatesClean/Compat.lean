import UseFc

/-! Independent uses of the comparison and the example interfaces. -/
noncomputable section
open Matrix QuantumCommon BlockDiagMemory QCert Filter
open scoped ComplexOrder Kronecker Topology
namespace ConsumerAlt
set_option maxHeartbeats 1800000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

theorem decision (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) :
    ∃ (j : Fin (altDim u.W v.W) → AltInterval × AltSphere u.W)
      (w : Fin (altDim u.W v.W) → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ c : ℝ, 1 ≤ c → ((∃ Ψ, WinMeets u v Ψ c) ↔
        ∃ C ∈ altDomain u v, 0 ≤ ∑ i, w i * altValue (altLine u v c) (j i) C) :=
  altScalar_iff hx hy u v

theorem reject (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (u : WinFace X) (v : WinFace Y) {c : ℝ} (hc : 1 ≤ c)
    (h : ¬ ∃ Ψ, WinMeets u v Ψ c) :
    ∃ N : ℕ, 2 ≤ N ∧ AltBox u v c N :=
  (altBox_global hx hy u v hc).mp h

theorem limit :
    Tendsto (fun c => (altFirst c : ℝ) * altDelta c) (𝓝[<] (2:ℝ)) (𝓝 altEdgeConstant) :=
  altFirst_limit

theorem denominator {c : ℝ} (hc : 1 ≤ c) (hd : c < 2) :
    IsLeast {N : ℕ | 2 ≤ N ∧ ∃ T : Finset ℚ,
      (∀ q ∈ T, WinLabel q ∧ q.den ≤ N) ∧ AltFails altEdgeSource altEdgeTarget c T}
      (altFirst c) :=
  altFirst_optimal hc hd

theorem normalized :
    Tendsto (fun N : ℕ => (N:ℝ)*altEdgeLoss N) atTop (𝓝 altEdgeConstant) :=
  altEdge_scaled

theorem coefficient : 0 < altEdgeConstant := altEdgeConstant_pos

theorem exactEdge : ∃ Ψ, WinMeets altEdgeSource altEdgeTarget Ψ 2 :=
  (altEdge_threshold 2).mpr le_rfl

theorem explicitFailure : ∃ N : ℕ, 2 ≤ N ∧ AltBox altPinSource altPinTarget 1 N := by
  exact reject (altPinPair_state (by norm_num) (by norm_num) 0).1
    (altPinPair_state (by norm_num) (by norm_num) 0).1 altPinSource altPinTarget
    le_rfl (by rw [altPin_threshold]; norm_num)

theorem strict : ¬ ∃ Ψ, WinMeets altPinSource altPinTarget Ψ 8 := by
  rw [altPin_threshold]
  norm_num

theorem phase :
    (∃ Ψ, WinMeets (altPhaseFace false) (altPhaseFace true) Ψ 1) ∧
    ¬ WinSDP (altPhaseFace false) (altPhaseFace true) 1 (winNetNat 2) altPhaseChoi :=
  ⟨⟨_, altPhaseChannel_meets⟩, altPhase_grid_failure⟩

/-- Exact cutoff for one fixed matrix against every finite mixed test. -/
theorem shared {c : ℝ} (hc : 1 ≤ c) (hd : c < 2) {N : ℕ} (hn : 2 ≤ N) :
    (∀ T : Finset ℚ, (∀ q ∈ T, WinLabel q ∧ q.den ≤ N) →
      WinSDP altEdgeSource altEdgeTarget c T 1) ↔ N < altFirst c := by
  have h := denominator hc hd
  constructor
  · intro hall
    by_contra! hl
    obtain ⟨T,hT,hbad⟩ := h.1.2
    have hh := hall T fun q hq => ⟨(hT q hq).1,(hT q hq).2.trans hl⟩
    exact (altFails_iff (altEdgePair_state 0).1 (altEdgeTarget_state 0).1 _ _ _ _).mp hbad 1 hh
  · intro hl T hT
    have he : ¬ ∀ C, ¬ WinSDP altEdgeSource altEdgeTarget c T C := by
      intro bad
      apply hl.not_ge
      apply h.2
      exact ⟨hn,T,hT,(altFails_iff (altEdgePair_state 0).1
        (altEdgeTarget_state 0).1 _ _ _ _).mpr bad⟩
    push Not at he
    obtain ⟨C,hC⟩ := he
    have hu : C = 1 := by
      have row := hC.2.1 () ()
      change (∑ j : Unit, C ((),j) ((),j)) = _ at row
      simp only [Finset.univ_unique, Finset.sum_singleton] at row
      change (C : Sq (Unit × Unit)) = 1
      ext ⟨⟨⟩,⟨⟩⟩ ⟨⟨⟩,⟨⟩⟩ : 1
      rw [Matrix.one_apply_eq]
      exact row
    rwa [← hu]

/-- A single matrix works on all mixed tests below the cutoff, while a
single label above the cutoff defeats every admissible matrix. -/
theorem transition {r R : ℝ} (lo : r < altEdgeConstant) (hi : altEdgeConstant < R) :
    ∀ᶠ c in 𝓝[<] (2:ℝ),
      (∀ (N : ℕ), 2 ≤ N → N * altDelta c ≤ r → ∀ T : Finset ℚ,
        (∀ q ∈ T, WinLabel q ∧ q.den ≤ N) →
        WinSDP altEdgeSource altEdgeTarget c T 1) ∧
      (∃ N : ℕ, 2 ≤ N ∧ N * altDelta c < R ∧
        ∀ C, ¬ WinSDP altEdgeSource altEdgeTarget c {altLeftPoint N} C) := by
  filter_upwards [Ico_mem_nhdsLT (by norm_num : (1:ℝ) < 2),
    limit.eventually (Ioo_mem_nhds lo hi)] with c hc h
  have hd := denominator hc.1 hc.2
  have hdlt : 0 < altDelta c := sub_pos.mpr
    (Real.log_lt_log (zero_lt_one.trans_le hc.1) hc.2)
  constructor
  · intro N hn hN
    apply (shared hc.1 hc.2 hn).mpr
    by_contra! hl
    exact h.1.not_ge ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hdlt.le).trans hN)
  · exact ⟨_,hd.1.1,h.2,(altFails_iff (altEdgePair_state 0).1
      (altEdgeTarget_state 0).1 _ _ _ _).mp ((altDen_iff hd.1.1 hc.1).mp hd.1.2)⟩

end ConsumerAlt
#print axioms ConsumerAlt.decision
#print axioms ConsumerAlt.reject
#print axioms ConsumerAlt.limit
#print axioms ConsumerAlt.denominator
#print axioms ConsumerAlt.normalized
#print axioms ConsumerAlt.coefficient
#print axioms ConsumerAlt.exactEdge
#print axioms ConsumerAlt.explicitFailure
#print axioms ConsumerAlt.strict
#print axioms ConsumerAlt.phase
#print axioms ConsumerAlt.shared
#print axioms ConsumerAlt.transition
#print axioms ConsumerAlt.ShiftTest
#print axioms ConsumerAlt.shiftLine
#print axioms ConsumerAlt.shift
#print axioms ConsumerAlt.shiftedOptimum
#print axioms ConsumerAlt.signedTranslate
#print axioms ConsumerAlt.positivePart
#print axioms ConsumerAlt.weakLower
#print axioms ConsumerAlt.requiredScale
#print axioms ConsumerAlt.sufficientScale
#print axioms ConsumerAlt.signedOptimum
#print axioms ConsumerAlt.signedBasis
#print axioms ConsumerAlt.reversePin
#print axioms ConsumerAlt.signedUniform
#print axioms ConsumerAlt.emptyShift
