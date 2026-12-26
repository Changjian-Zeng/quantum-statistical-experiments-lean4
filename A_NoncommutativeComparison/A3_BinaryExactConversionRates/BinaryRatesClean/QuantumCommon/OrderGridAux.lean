import QuantumCommon.OrderRealGrid

/-! Checking the hypotheses of a physical cyclic lift, including
singular inputs and outputs. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory Filter
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B P : Sq I} {K L S : Sq J} {x y a s : ℝ} {n m : ℕ}

theorem grid_nonorth (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hp : 0 < commonProfile A B 0) : A*B ≠ 0 := by
  obtain ⟨W,hw,haw,_,hwB,ew,_⟩ := profile_zero_short ha hb
  intro eq
  have e : A*W=0 := by
    have h := domain_fix (E:=1+A) hw hb hwB (by rw [Matrix.add_mul,Matrix.one_mul,eq,add_zero])
    rwa [Matrix.add_mul,Matrix.one_mul,add_eq_left] at h
  have h := domain_fix (E:=1+W) hw ha (domain_of_le haw)
    (by rw [Matrix.add_mul,Matrix.one_mul,← hw.1.eq,← ha.1.eq,← conjTranspose_mul,e,
      conjTranspose_zero,add_zero])
  rw [Matrix.add_mul,Matrix.one_mul,add_eq_left] at h
  have hz := Matrix.conjTranspose_mul_self_eq_zero.mp
    (show Wᴴ * W = 0 by rwa [hw.1.eq])
  rw [← ew,hz] at hp
  simp at hp

theorem grid_target_nonorth (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hm : 0 < m)
    (h : plainBlocks (crossPair x y) (binaryRows A B) n m) : A*B ≠ 0 := by
  have hx' : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  have hy' : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy.1.le,hy.2⟩
  have hs : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have g := shared_profile_order_all (crossLeft_state hx') (crossRight_state hy')
    ha hb (ordinary_shared h) _ hs
  rw [cross_profile hx' hy' hs,edgeSeg,ite_eq_left ⟨hx.1,hy.1⟩,zero_mul,exp_zero,mul_one] at g
  apply grid_nonorth ha.1 hb.1
  apply (profile_nn ha.1 hb.1 0 hs).lt_of_ne
  intro e
  rw [← e,zero_pow hm.ne'] at g
  exact (pow_pos hx.1 n).not_ge g

theorem grid_source_nonorth (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1) :
    crossLeft x * crossRight y ≠ 0 := by
  have hx' : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  have hy' : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy.1.le,hy.2⟩
  apply grid_nonorth (crossLeft_state hx').1 (crossRight_state hy').1
  rw [cross_profile hx' hy' (Set.left_mem_Icc.mpr zero_le_one),edgeSeg,
    ite_eq_left ⟨hx.1,hy.1⟩,zero_mul,exp_zero,mul_one]
  exact hx.1

theorem grid_empty (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (i : ℕ) :
    overlapBlocks (crossPair x y) (binaryRows A B) i 0 := by
  apply overlap_contains_shared
  apply ordinary_shared
  have h : BlockStable (plainBlocks (crossPair x y) (binaryRows A B)) := by
    apply plain_stable
    · intro a
      fin_cases a
      · exact (crossLeft_state ⟨hx.1.le,hx.2⟩).2
      · exact (crossRight_state ⟨hy.1.le,hy.2⟩).2
    · intro a
      fin_cases a
      · exact ha.2
      · exact hb.2
  exact h.empty i

end QuantumCommon
