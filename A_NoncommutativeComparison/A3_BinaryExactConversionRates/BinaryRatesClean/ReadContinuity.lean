import RealFamily

noncomputable section
namespace CircleRead
open Matrix Filter Topology JointGrid QCert
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem read_limit {L : Type} [Fintype L] (W : Packet L) {k : ℕ → PhaseLabel L}
    {i : PhaseLabel L} (h : Tendsto (fun n => gapMass (k n) i) atTop (𝓝 0)) :
    Tendsto (fun n => readOp (k n) W) atTop (𝓝 (readOp i W)) := by
  obtain ⟨C, _, hc⟩ := read_ratio W
  let t := fun n => C * gapMass (k n) i
  let U := fun n => Real.exp (t n) • readOp i W
  let V := fun n => Real.exp (-t n) • readOp i W
  have up (n : ℕ) : readOp (k n) W ≤ U n := gap_le _ W _ C hc
  have lo (n : ℕ) : V n ≤ readOp (k n) W := by
    have a := gap_le i W (k n) C hc
    have e : gapMass i (k n) = gapMass (k n) i := by simp [gapMass, ne_comm]
    rw [e] at a
    have b := smul_le_smul_of_nonneg_left a (Real.exp_pos (-t n)).le
    rw [smul_smul, ← Real.exp_add, show -t n + C * gapMass (k n) i = 0 from neg_add_cancel _,
      Real.exp_zero, one_smul] at b
    exact b
  have ht : Tendsto t atTop (𝓝 0) := by simpa using h.const_mul C
  have hu : Tendsto U atTop (𝓝 (readOp i W)) := by
    simpa using ht.rexp.smul (tendsto_const_nhds (x := readOp i W))
  have hv : Tendsto V atTop (𝓝 (readOp i W)) := by
    simpa using ht.neg.rexp.smul (tendsto_const_nhds (x := readOp i W))
  have huv : Tendsto (fun n => U n - V n) atTop (𝓝 0) := by simpa using hu.sub hv
  have hz : Tendsto (fun n => readOp (k n) W - V n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ (tendsto_zero_iff_norm_tendsto_zero.mp huv)
    exact fun n => CStarAlgebra.norm_le_norm_of_le_of_nonneg
      (sub_le_sub (up n) le_rfl) (sub_nonneg.mpr (lo n))
  simpa using hz.add hv

end CircleRead
#print axioms CircleRead.read_limit
