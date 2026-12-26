import LimitNonnegative

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory Filter

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G}
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (t : HasAnchor B) (a b : ℕ)

include hz hy t

theorem limit_excludes {ε : ℝ} (h : ε < anchorLimit Z B a b) (k : ℕ) (p : 0 < k) :
    ¬ FcAt (fcBlock (swapPair (fcBlock Z a)) k) (fcBlock (swapPair (fcBlock B b)) k)
      {1} (ε * k) := by
  intro q
  have d := fcLimit_le (swap_state (fcBlock_state hz a)) (swap_state (fcBlock_state hy b))
    (anchor_feasible hz hy t a b) p q
  rw [mul_div_cancel_right₀ _ (Nat.cast_pos.mpr p).ne'] at d
  exact h.not_ge d

theorem limit_gap_eventually :
    0 < anchorLimit Z B a b ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k : ℕ in atTop,
      ¬ FcAt (fcBlock (swapPair (fcBlock Z a)) k) (fcBlock (swapPair (fcBlock B b)) k)
        {1} (ε * k) := by
  constructor
  · intro d
    exact ⟨_, half_pos d, (eventually_gt_atTop 0).mono
      (fun k p => limit_excludes hz hy t a b (half_lt_self d) k p)⟩
  · rintro ⟨ε,p,g⟩
    have nn : 0 ≤ anchorLimit Z B a b :=
      (fcLimit_spec (swap_state (fcBlock_state hz a)) (swap_state (fcBlock_state hy b))
        (anchor_feasible hz hy t a b)).2.1
    apply lt_of_le_of_ne nn
    intro z
    obtain ⟨_,ne,f⟩ := (g.and ((anchor_eventually hz hy t a b).mp z.symm ε p)).exists
    exact ne f

theorem limit_gap :
    0 < anchorLimit Z B a b ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 0 < k →
      ¬ FcAt (fcBlock (swapPair (fcBlock Z a)) k) (fcBlock (swapPair (fcBlock B b)) k)
        {1} (ε * k) := by
  constructor
  · intro d
    exact ⟨_, half_pos d, limit_excludes hz hy t a b (half_lt_self d)⟩
  · rintro ⟨ε,p,g⟩
    exact (limit_gap_eventually hz hy t a b).mpr
      ⟨ε,p,(eventually_gt_atTop 0).mono (fun k pk => g k pk)⟩

end ArcOrder
#print axioms ArcOrder.limit_excludes
#print axioms ArcOrder.limit_gap_eventually
#print axioms ArcOrder.limit_gap
