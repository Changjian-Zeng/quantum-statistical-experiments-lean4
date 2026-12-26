import UpperSequence
import PhaseCorrect

noncomputable section
namespace CircleRead
open Matrix QCert JointGrid ExteriorPowers SphereCalculus Filter Topology
open scoped MatrixOrder ComplexOrder

theorem repair_sequence {L : Type} [Fintype L] (W : Packet L) (k : ℕ → PhaseLabel L)
    (p : L → ℝ) (n : ∀ l, 0 ≤ p l) (t : ∑ l, p l = 1)
    (c : Tendsto (fun j => freq (k j)) atTop (𝓝 p)) (B : Sq W.D) (b : B.PosDef)
    (h : ∀ x : W.D → ℂ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      low (k j) W x ≤ (star x ⬝ᵥ B *ᵥ x).re + ε)
    (δ : ℝ) (d : 0 < δ) :
    ∃ j : PhaseLabel L, freq j = p ∧ Real.exp (-δ) • (readOp j W)⁻¹ ≤ B := by
  have u := upper_sequence (fun i => (readOp (k i) W)⁻¹)
    (fun i => (read_pos (k i) W).inv) B b (fun x ε pe => by
      filter_upwards [h x ε pe] with i hi
      rwa [← read_value] at hi) (δ/2) (half_pos d)
  obtain ⟨C,_,adj⟩ := read_adjust W p n t
  have z : Tendsto (fun i => C * dist (freq (k i)) p) atTop (𝓝 0) := by
    simpa using (c.dist (tendsto_const_nhds (x := p))).const_mul C
  obtain ⟨i,hi,ci⟩ := (u.and (z.eventually (gt_mem_nhds (half_pos d)))).exists
  obtain ⟨j,eq,v⟩ := adj (k i)
  refine ⟨j, eq, ?_⟩
  have r := v.trans (ratio_exp (read_pos j W) ci.le)
  have w : Real.exp (-(δ/2)) • (readOp j W)⁻¹ ≤ (readOp (k i) W)⁻¹ := by
    apply RegularBridge.read_le ((read_pos j W).inv.smul (Real.exp_pos _)).1
      (read_pos (k i) W).inv.1
    intro x
    have e := inverse_antitone (read_pos (k i) W) ((read_pos j W).smul (Real.exp_pos _)) r x
    rw [← neg_neg (δ/2), inverse_exp_neg] at e
    rw [Matrix.smul_mulVec, dotProduct_smul, Complex.smul_re, smul_eq_mul]
    exact e
  have a := smul_le_smul_of_nonneg_left (w.trans hi) (Real.exp_pos (-(δ/2))).le
  rw [smul_smul, smul_smul, ← Real.exp_add, ← Real.exp_add,
    show -(δ/2) + -(δ/2) = -δ by ring, neg_add_cancel, Real.exp_zero, one_smul] at a
  exact a

end CircleRead
#print axioms CircleRead.repair_sequence
