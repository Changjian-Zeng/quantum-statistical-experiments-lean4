import QuantumCommon.OrderPolicy
import QuantumCommon.OrderShortBetaFace

/-! A one-block decision using strict profile order and the two
secondary endpoint weights. Neither a catalyst dimension nor an
arbitrary integer repetition appears in the test. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory Filter
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B P : Sq I} {K L S : Sq J} {x y a s : ℝ} {n m : ℕ}

theorem ordinary_swap (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (n m : ℕ) :
    plainBlocks (crossPair x y) (binaryRows A B) n m ↔
      plainBlocks (crossPair y x) (binaryRows B A) n m := by
  have hx' : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  have hy' : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy.1.le,hy.2⟩
  rw [ordinary_iff_order hx' hy' ha hb,ordinary_iff_order hy' hx' hb ha]
  exact exists_congr fun _ => and_congr_right fun _ => and_comm

theorem endpoint_decision (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (n : ℕ) (hm : 0 < m) :
    let test := (∀ s ∈ Set.Icc (0:ℝ) 1, edgeSeg x y s ^ n < commonProfile A B s ^ m) ∨
      (x^n = commonProfile A B 0 ^ m ∧ y^n ≤ shortBeta A B ^ m) ∨
      (y^n = commonProfile A B 1 ^ m ∧ x^n ≤ shortBeta B A ^ m)
    let X := crossPair x y
    let Y := binaryRows A B
    (sharedBlocks X Y n m ↔ test) ∧ (overlapBlocks X Y n m ↔ test) := by
  intro test X Y
  have e : sharedBlocks X Y n m ↔ test := by
    have hx' : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
    have hy' : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy.1.le,hy.2⟩
    have e₀ : edgeSeg x y 0 = x := by
      rw [edgeSeg,ite_eq_left ⟨hx.1,hy.1⟩,zero_mul,exp_zero,mul_one]
    have e₁ : edgeSeg x y 1 = y := by
      rw [edgeSeg,ite_eq_left ⟨hx.1,hy.1⟩,one_mul,exp_log (div_pos hy.1 hx.1),
        mul_div_cancel₀ _ hx.1.ne']
    have rev (eq : y^n = commonProfile A B 1 ^ m) :
        sharedBlocks X Y n m ↔ x^n ≤ shortBeta B A ^ m := by
      have e := endpoint_block_cancel hx hy ha hb (Or.inr eq)
      rw [profile_one_swap ha.1 hb.1] at eq
      exact e.trans ((ordinary_swap hx hy ha hb n m).trans (short_beta_iff hy hx hb ha eq).1)
    constructor
    · intro h
      have g (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
          edgeSeg x y s ^ n ≤ commonProfile A B s ^ m := by
        have u := shared_profile_order_all (crossLeft_state hx') (crossRight_state hy') ha hb h s hs
        rwa [cross_profile hx' hy' hs] at u
      rcases (g 0 ⟨le_rfl,zero_le_one⟩).lt_or_eq with l|e
      · rcases (g 1 ⟨zero_le_one,le_rfl⟩).lt_or_eq with u|e
        · exact Or.inl (strict_of_ends hx hy ha hb hm l u h)
        rw [e₁] at e
        exact Or.inr (Or.inr ⟨e,(rev e).mp h⟩)
      rw [e₀] at e
      exact Or.inr (Or.inl ⟨e,(short_beta_iff hx hy ha hb e).2.1.mp h⟩)
    · rintro (hs|⟨eq,h⟩|⟨eq,h⟩)
      · obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop (0:ℕ)).and
          (cross_to_eventually hx hy ha hb hm hs)).exists
        exact cross_shared_cycle hx hy ha hb hk hk'
      · exact (short_beta_iff hx hy ha hb eq).2.1.mpr h
      · exact (rev eq).mpr h
  exact ⟨e,(positive_policy hx hy ha hb n m).trans e⟩

end QuantumCommon
