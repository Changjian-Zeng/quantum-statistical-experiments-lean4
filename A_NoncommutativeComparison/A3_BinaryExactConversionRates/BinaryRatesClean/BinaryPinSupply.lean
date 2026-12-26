import PairPinLabel
import TestPower
import QuantumCommon.Sufficient
import QuantumCommon.Obstructions

noncomputable section
namespace PinnedRates.Faithful
open Matrix QuantumCommon BlockDiagMemory QCert AnchorLift Real
open JointGrid (Packet)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1500000

theorem pair_pow (X : Packet (Fin 2)) (n : ℕ) : tag X ^ n = tag (X.tensor n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    symm
    apply tag_eq.mpr
    let e := Equiv.ofUnique (Fin 0 → X.D) Unit
    apply pair_reindex e
    intro i
    change (1:Sq Unit).submatrix e e = tensorPowerMat (X.val i) 0
    rw [submatrix_one_equiv, JointGrid.tensor_zero]
  | succ n ih =>
    rw [pow_succ',ih]
    exact (tag_eq.mpr (pair_split X n)).symm

theorem pair_distinct {X : Packet (Fin 2)} (hx : N (tag X)) (ne : tag X ≠ 1) :
    X.val 0 ≠ X.val 1 := by
  intro e
  obtain ⟨Φ,f⟩ := constant_state_channel Unit (X.val 0) ((normal_tag X).mp hx 0)
  apply ne
  change tag X = tag (Packet.one _)
  apply tag_eq.mpr
  refine ⟨rel_tag.mp (forget_unit hx), Φ, fun i => ?_⟩
  change Φ.apply 1 = X.val i
  rw [f]
  fin_cases i <;> simp [e]

theorem pair_supply {x y : Space} (hx : N x) (ne : x ≠ 1) (hy : N y) :
    ∃ n : ℕ, Rel (x^n) y := by
  obtain ⟨X,rfl⟩ := tag_surj x
  obtain ⟨Y,rfl⟩ := tag_surj y
  have dx := pair_distinct hx ne
  have q : Nonempty Y.D := tag_nonempty (by
    intro e
    have z := hy 0
    rw [e,map_zero] at z
    exact zero_ne_one z)
  have full (i : Fin 2) : LinearMap.range (Y.val i).mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr (Y.hp i).isUnit)
  have tests : SupportTests X.val Y.val := by
    refine ⟨?_,fun i j _ => by rw [full,full],?_⟩
    · intro i j e
      fin_cases i <;> fin_cases j
      · rfl
      · exact (dx e).elim
      · exact (dx e.symm).elim
      · rfl
    · intro S T _
      obtain ⟨v,hv⟩ := exists_ne (0 : Y.D → ℂ)
      exact ⟨v,v,fun i _ => by rw [full]; trivial,fun i _ => by rw [full]; trivial,
        fun e => hv (dotProduct_star_self_eq_zero.mp e)⟩
  obtain ⟨n,_,h⟩ := prepare_of_tests ((normal_tag X).mp hx) ((normal_tag Y).mp hy) tests
  exact ⟨n,by rw [pair_pow,rel_tag]; exact h⟩

end PinnedRates.Faithful
#print axioms PinnedRates.Faithful.pair_pow
#print axioms PinnedRates.Faithful.pair_distinct
#print axioms PinnedRates.Faithful.pair_supply
