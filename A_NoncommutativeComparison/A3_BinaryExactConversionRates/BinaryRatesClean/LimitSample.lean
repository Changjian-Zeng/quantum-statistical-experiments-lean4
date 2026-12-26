import MeshBound

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert BlockDiagMemory Filter WordFixed

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

theorem limit_sample (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hY : LinearMap.range (Y 0).mulVecLin ≤ LinearMap.range (Y 1).mulVecLin)
    {c : ℝ} (cost : fcLimit (reverseRows Z) (reverseRows Y) {1} ≤ c)
    {h ε : ℝ} (hp : 0 < h) (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      FcAt (fcBlock (reverseRows Z) n) (fcBlock (reverseRows Y) n) {1} ((c+ε/2)*n) ∧
      ∀ e : ℕ, 0 < e → e ≤ (n+1)^(Fintype.card I ^ 2)*(n+1)^(Fintype.card G ^ 2) →
        Real.log e ≤ h*((c+ε)*n-(c+ε/2)*n) := by
  have x := reverse_state hz
  have y := reverse_state hy
  have f := fcAt_one_of_range x y hY
  have l := cost.trans_lt (lt_add_of_pos_right c (half_pos ep))
  have p := ((fcLimit_spec x y f).2.1.trans l.le)
  obtain ⟨M,_,bd⟩ := env_cutoff (h*ε) (mul_pos hp ep) (Fintype.card I^2) (Fintype.card G^2) 1
  filter_upwards [fcLimit_above x y f l,eventually_ge_atTop M] with n a b
  constructor
  · rw [mul_comm (c+ε/2)]
    exact (fcRows_power_iff x (fcBlock_state y n) p n).mp a
  · intro e pe he
    linarith only [bd n b e pe he]

end AnchorLift
#print axioms AnchorLift.limit_sample
