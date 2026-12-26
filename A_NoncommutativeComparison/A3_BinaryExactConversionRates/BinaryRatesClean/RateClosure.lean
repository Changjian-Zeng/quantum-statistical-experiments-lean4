import ArcResult

noncomputable section
namespace ArcOrder
open SlopeForms ArcForms JointGrid QuantumCommon Matrix BlockDiagMemory QCert WordFixed Filter Topology

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G}
    {hz : ∀ i, IsQuantumState (Z i)} {hy : ∀ i, IsQuantumState (B i)}

theorem phase_eventual (hm : HasMeet B)
    (h : ∀ x ∈ blockSlopes (plainBlocks Z B), PhaseBound hz hy x) {r : ℝ}
    (p : EventuallyFloor (plainBlocks Z B) r) (hr : 0 ≤ r) : PhaseBound hz hy r := by
  obtain ⟨N, p⟩ := p
  apply bound_limit hm ((tendsto_nat_floor_mul_div_atTop hr).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (0 : ℕ)] with n hn pn
  exact h _ ⟨n, _, pn, p n hn, rfl⟩

theorem phase_strict (hm : HasMeet B)
    (h : ∀ x ∈ blockSlopes (plainBlocks Z B), PhaseBound hz hy x) {R : ℝ}
    (nn : 0 ≤ R) (p : ∀ r : ℝ, 0 ≤ r → r < R → EventuallyFloor (plainBlocks Z B) r) :
    PhaseBound hz hy R := by
  rcases nn.eq_or_lt with e | pos
  · have stable := plain_stable Z B (fun i => (hz i).2) (fun i => (hy i).2)
    exact h _ ⟨1, 0, one_pos, stable.empty 1, by simp [← e]⟩
  have closed := bound_closed (hz := hz) (hy := hy) hm
  change R ∈ {x | PhaseBound hz hy x}
  rw [← closed.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨r, lo, hi⟩ := exists_between (max_lt pos (sub_lt_self R he))
  obtain ⟨pr, near⟩ := max_lt_iff.mp lo
  refine ⟨r, phase_eventual hm h (p r pr.le hi) pr.le, ?_⟩
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hi)]
  linarith

end ArcOrder
#print axioms ArcOrder.phase_eventual
#print axioms ArcOrder.phase_strict
