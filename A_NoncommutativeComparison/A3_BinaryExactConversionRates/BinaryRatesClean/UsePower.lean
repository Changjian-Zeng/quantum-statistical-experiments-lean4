import AngleTags
noncomputable section
namespace ConsumerPower
open Matrix QuantumCommon QCert BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 2200000

variable {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
  {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq O}

omit [DecidableEq I] in
theorem topRoot {M : Sq I} (hm : M ≠ 0) (n : ℕ) :
    atTopRoot (tensorPowerMat M n) = (atTopRoot M)^n := by
  obtain ⟨D,fi,v,E,i,h,he,hmax⟩ := atAngle_root_spec (atAngle_tensor_nonzero hm n)
  obtain ⟨j,hj,_,hup⟩ := atAngle_top hm h
  rw [he,← hj]
  exact le_antisymm (hup i) (sqrt_le_sqrt (hmax j))

theorem power (hZ : ∀ i, IsQuantumState (Z i)) (hx : Z 0 * Z 1 ≠ 0)
    (n : ℕ) {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    atG (fcBlock Z n) u v = n * atG Z u v := by
  have hm := ((atG_read hZ hx).envelope hZ hu hv).ne
  unfold atG atSchattenCost
  rw [atKernel_tensor hZ]
  split
  · rw [topRoot hm,log_pow]
    ring
  · rename_i h
    have hs : 0 < (u+v)/2 := lt_of_le_of_ne (by linarith [hu.1,hv.1]) (Ne.symm h)
    rw [atMoment_tensor _ hs,log_pow]
    ring

theorem block (hZ : ∀ i, IsQuantumState (Z i)) (hY : ∀ i, IsQuantumState (Y i))
    (hx : Z 0 * Z 1 ≠ 0) (hy : Y 0 * Y 1 ≠ 0)
    {n m : ℕ} (he : plainBlocks Z Y n m) : AtCompare Z Y n m := by
  intro u v hu hv
  have hi := atG_dpi (fcBlock_state hZ n) (fcBlock_state hY m)
    (atAngle_tensor_pair hx n) (atAngle_tensor_pair hy m) he hu hv
  rw [power hY hy m hu hv,power hZ hx n hu hv] at hi
  exact hi

theorem upper (hZ : ∀ i, IsQuantumState (Z i)) (hY : ∀ i, IsQuantumState (Y i))
    (hx : Z 0 * Z 1 ≠ 0) (hy : Y 0 * Y 1 ≠ 0)
    {r : ℝ} (he : EventuallyFloor (plainBlocks Z Y) r)
    {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    r * atG Y u v ≤ atG Z u v := by
  obtain ⟨N,h⟩ := he
  by_contra! hh
  have hd := sub_pos.mpr hh
  obtain ⟨n,hn⟩ := exists_nat_gt (max (N:ℝ) (atG Y u v / (r*atG Y u v - atG Z u v)))
  have h₁ := (div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt hn)
  have h₂ : N ≤ n := Nat.cast_le.mp ((le_max_left _ _).trans hn.le)
  have h₃ := block hZ hY hx hy (h n h₂) u v hu hv
  have h₄ := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (r*n)).le
    ((atG_read hY hy).nonneg hY hu hv)
  linarith only [h₁,h₃,h₄]

theorem cutoff (hZ : ∀ i, IsQuantumState (Z i)) (hY : ∀ i, IsQuantumState (Y i))
    (hx : Z 0 * Z 1 ≠ 0) (hy : Y 0 * Y 1 ≠ 0) {r u v : ℝ}
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hh : atG Z u v < r * atG Y u v) :
    ∀ n m : ℕ, atG Y u v / (r*atG Y u v-atG Z u v) < n →
      ⌊r*n⌋₊ ≤ m → ¬ plainBlocks Z Y n m := by
  intro n m hn hm he
  have h₁ := (div_lt_iff₀ (sub_pos.mpr hh)).mp hn
  have h₂ := block hZ hY hx hy he u v hu hv
  have hy' := (atG_read hY hy).nonneg hY hu hv
  have h₃ := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (r*n)).le hy'
  have h₄ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hy'
  linarith only [h₁,h₂,h₃,h₄]

theorem oneBlock (hx : ∀ i, IsQuantumState (Z i)) (hnz : Z 0 * Z 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin) :
    ∃ a : ℝ, 0 < a ∧ ∀ {D F : Type} [Fintype D] [DecidableEq D] [Nonempty D]
      [Fintype F] [DecidableEq F] [Nonempty F] {B : Fin 2 → Sq D}
      {z : Fin 2 → F → ℂ} {n b : ℕ} {S : Fin 2 → Sq (Fin b → D)} {L r t : ℝ},
      (∀ i, IsQuantumState (B i)) → B 0 * B 1 ≠ 0 →
      (∀ i, star (z i) ⬝ᵥ z i = 1) → ‖star (z 0) ⬝ᵥ z 1‖ = t → 0 < t → t < 1 →
      0 ≤ L → (∀ i, LoewnerLE (S i) ((L : ℂ) • fcBlock B b i)) →
      JdGramInput (fcBlock Z n) S z →
      let N := n + ⌈log (1+L) / a⌉₊
      AtCompare Z B N b → 0 < N → 0 ≤ r → r*N < b →
      EventuallyFloor (plainBlocks Z B) r := by
  obtain ⟨a,ha,h⟩ := jdJoint_detect hx h₀ h₁
  refine ⟨a,ha,?_⟩
  intro D F _ _ _ _ _ _ B z n b S L r t hy hnB hz he ht hu hL hs hg N hc hn hr hlt
  have hb : 0 < b := Nat.cast_pos.mp ((mul_nonneg hr (Nat.cast_nonneg N)).trans_lt hlt)
  exact h hy hz hL hs hg ((atCompare_phase hx hy hnz hnB ht hu hn hb hz he).mpr hc)
    hn hr hlt

end ConsumerPower
#print axioms ConsumerPower.topRoot
#print axioms ConsumerPower.power
#print axioms ConsumerPower.block
#print axioms ConsumerPower.upper
#print axioms ConsumerPower.cutoff
#print axioms ConsumerPower.oneBlock
