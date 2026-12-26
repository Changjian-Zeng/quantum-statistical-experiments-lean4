import BothConclusion

noncomputable section
namespace SlopeForms
open JointGrid Matrix QuantumCommon QCert BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G}

theorem square_power (hz : ∀ i, IsQuantumState (Z i)) (hnz : Z 0 * Z 1 ≠ 0)
    (n : ℕ) {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    atG (fcBlock Z n) u v = n * atG Z u v := by
  have hm := ((atG_read hz hnz).envelope hz hu hv).ne
  unfold atG atSchattenCost
  rw [atKernel_tensor hz]
  split
  · have e : atTopRoot (tensorPowerMat (atKernel Z u v) n) = atTopRoot (atKernel Z u v) ^ n := by
      obtain ⟨D,fi,t,P,i,h,q,mx⟩ := atAngle_root_spec (atAngle_tensor_nonzero hm n)
      obtain ⟨j,hj,_,b⟩ := atAngle_top hm h
      rw [q,← hj]
      exact le_antisymm (b i) (sqrt_le_sqrt (mx j))
    rw [e,log_pow]
    ring
  · rename_i h
    have hs : 0 < (u+v)/2 := lt_of_le_of_ne (by linarith [hu.1,hv.1]) (Ne.symm h)
    rw [atMoment_tensor _ hs,log_pow]
    ring

theorem square_necessary (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0) {x : ℝ}
    (h : x ∈ blockSlopes (plainBlocks Z B)) : SquareRate Z B x := by
  obtain ⟨n,m,hn,f,rfl⟩ := h
  intro u v hu hv
  have a := atG_dpi (fcBlock_state hz n) (fcBlock_state hy m)
    (atAngle_tensor_pair hnz n) (atAngle_tensor_pair hny m) f hu hv
  rw [square_power hy hny m hu hv,square_power hz hnz n hu hv] at a
  rw [div_mul_eq_mul_div,div_le_iff₀ (Nat.cast_pos.mpr hn),mul_comm (atG Z u v)]
  exact a

end SlopeForms
#print axioms SlopeForms.square_power
#print axioms SlopeForms.square_necessary