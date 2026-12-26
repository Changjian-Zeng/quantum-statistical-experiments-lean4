import ReadCriterion

noncomputable section
namespace CircleRead
open Matrix QCert JointGrid CircleLimits
open scoped MatrixOrder ComplexOrder

theorem ratio_exp {D : Type} [Fintype D] [DecidableEq D] {A : Sq D}
    (a : A.PosDef) {s t : ℝ} (h : s ≤ t) : Real.exp s • A ≤ Real.exp t • A :=
  smul_le_smul_of_nonneg_right (Real.exp_le_exp.mpr h) a.posSemidef.nonneg

theorem read_ratio {L : Type} [Fintype L] (W : Packet L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i j : L, W.val i ≤ Real.exp C • W.val j := by
  cases isEmpty_or_nonempty W.D with
  | inl empty => exact ⟨0, le_rfl, fun _ _ => (Subsingleton.elim _ _).le⟩
  | inr inhabited =>
    obtain ⟨d, K, _, p, box⟩ := direction_interval W.hp
    refine ⟨max 0 (Real.log K), le_max_left _ _, fun i j => ?_⟩
    calc
      W.val i ≤ (K * d) • (1 : Sq W.D) := (box i).2
      _ = K • (d • (1 : Sq W.D)) := (smul_smul K d _).symm
      _ ≤ K • W.val j := smul_le_smul_of_nonneg_left (box j).1 p.le
      _ = Real.exp (Real.log K) • W.val j := by rw [Real.exp_log p]
      _ ≤ _ := ratio_exp (W.hp j) (le_max_right _ _)

end CircleRead

#print axioms CircleRead.ratio_exp
#print axioms CircleRead.read_ratio
