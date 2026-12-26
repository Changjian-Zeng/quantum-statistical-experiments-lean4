import ReverseRows

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert BlockDiagMemory

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

theorem cost_limit (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hY : LinearMap.range (Y 0).mulVecLin ≤ LinearMap.range (Y 1).mulVecLin)
    {n : ℕ} (hn : 0 < n) {t : ℝ}
    (g : ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 0 ≤ R ∧ ∀ k : ℕ,
      FcAt (fcBlock (reverseRows (fcBlock Z n)) k) (fcBlock (reverseRows (fcBlock Y n)) k)
        {1} (k*δ+2*R+k*t)) :
    fcLimit (reverseRows Z) (reverseRows Y) {1} ≤ t/n := by
  have x := reverse_state hz
  have y := reverse_state hy
  have feas := fcAt_one_of_range x y hY
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  apply (le_div_iff₀ np).mpr
  by_contra! gt
  let δ := (fcLimit (reverseRows Z) (reverseRows Y) {1} * n - t) / 2
  have p : 0 < δ := half_pos (sub_pos.mpr gt)
  obtain ⟨R,r,u⟩ := g δ p
  obtain ⟨k,large⟩ := exists_nat_gt (2*R/δ)
  have pk : 0 < k := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) large)
  have e := u k
  rw [reverse_block,reverse_block] at e
  have b := fcAt_transport (jdNest (reverseRows Z) k n).2 (jdNest (reverseRows Y) k n).1 e
  have pos := Nat.mul_pos pk hn
  have v := (le_div_iff₀ (Nat.cast_pos.mpr pos : (0:ℝ) < ↑(k*n))).mp
    (fcLimit_le x y feas pos b)
  rw [Nat.cast_mul] at v
  have w := (div_lt_iff₀ p).mp large
  dsimp only [δ] at v w
  linarith only [v,w]

end AnchorLift
#print axioms AnchorLift.cost_limit
