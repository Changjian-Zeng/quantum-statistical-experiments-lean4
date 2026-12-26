import GaussianRange
import SpectralReturn.Boundary

noncomputable section
namespace SpectralReturn
open Real Matrix LatticeReturn QuantumCommon FlagCriteria.Radius BlockDiagMemory
open Filter Topology AuxiliaryRadius
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000

variable {C D : Step} {J : ℝ}

theorem space_card (e : ℕ) : Fintype.card (Space e) = 2^(e+1) := by
  induction e with
  | zero => exact (Fintype.card_fin 2).trans (pow_one _).symm
  | succ e ih =>
    change Fintype.card (Space e × Fin 2) = _
    rw [Fintype.card_prod,Fintype.card_fin,ih,pow_succ 2 (e+1)]

def Conclusions (C D : Step) (J : ℝ) (k e M : ℕ) : Prop :=
  let q := 1/(M:ℝ)
  let X := attach C e q
  let Y := attach D e q
  let u := C.variance 0 + spread e q
  let v := D.variance 0 + spread e q
  let j := J + cost e q
  0 < M ∧ 0 < q ∧ 0 < j ∧ 0 < u ∧ u < v ∧
  j*((k:ℝ)-1) < log (√(v/u)) ∧ log (√(v/u)) < j*(k:ℝ) ∧
  (∀ i, IsFaithfulState (X i) ∧ IsFaithfulState (Y i)) ∧
  ¬Commute (X 0) (X 1) ∧ ¬Commute (Y 0) (Y 1) ∧
  Boundaries X Y k ∧ PairUpper X Y (k-1) (radius (C.variance 0) (D.variance 0) J) ∧
  ∀ d : ℕ, 1 ≤ d → d < k →
    Necessary X Y d (threshold u v j d) ∧
    ∃ R : ℝ, 0 < R ∧
      IsLeast (GaussianRange.values (C.variance 0) (D.variance 0) R) (exp ((d:ℝ)*J)) ∧
      (∀ r : ℝ, 0 ≤ r →
        IsLeast (GaussianRange.values (C.variance 0) (D.variance 0) r) (exp ((d:ℝ)*J)) → r = R) ∧
      radiusLimit C.diagonal D.diagonal d R ∧ classicalUpper X Y d R

theorem conclusion (h : Contact C D J) (hj : 0 < J) (hs : J ≤ 1/10)
    (k : ℕ) (hk : 2 ≤ k)
    (level : log (√(D.variance 0 / C.variance 0)) = J*((k:ℝ)-1/2)) (e : ℕ) :
    ∀ᶠ M : ℕ in atTop, Conclusions C D J k e M := by
  have ev := levels (C.variance_pos 0) h.spread hj k hk level (var_limit e) (cost_limit e)
  filter_upwards [ev,eventually_gt_atTop 0] with M ok hM
  let q := 1/(M:ℝ)
  let u := C.variance 0 + spread e q
  let v := D.variance 0 + spread e q
  let j := J + cost e q
  obtain ⟨hq,hj',lo,hi⟩ := ok
  have pos : 0 < u := add_pos_of_pos_of_nonneg (C.variance_pos _)
    (mul_nonneg (sq_nonneg _) ((profile e q).variance_pos 0).le)
  have lt : u < v := add_lt_add_left h.spread _
  have cut (d : ℕ) (hd : d < k) :
      Necessary (attach C e q) (attach D e q) d (threshold u v j d) := by
    apply necessary h e M hM d
    have le : (d:ℝ) ≤ (k:ℝ)-1 := by
      rw [le_sub_iff_add_le]
      exact_mod_cast hd
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left le hj'.le).trans_lt lo
  obtain ⟨bd,p⟩ := boundaries h hj hs hk level e (cut (k-1) (by omega))
  refine ⟨hM,hq,hj',pos,lt,lo,hi,fun i => ⟨full C e q i,full D e q i⟩,
    noncommuting C e hq,noncommuting D e hq,bd,p,fun d hd hd' => ?_⟩
  obtain ⟨R,hr,mn,un,_,up,lim⟩ := GaussianRange.all_gains h hj k level d hd hd'
  exact ⟨cut d hd',R,hr,mn,un,lim,lift_upper up e q⟩

theorem concrete (k : ℕ) (hk : 2 ≤ k) :
    ∃ (B : ℕ) (a : ℝ) (hb : 1 < (B:ℝ)) (ha : 0 < a) (ha' : a < 1),
      let C := Family.spread B a hb ha ha'
      Contact C Family.base Family.cost ∧ C.variance 0 = Family.target k ∧
      ∀ E : ℕ, 0 < E → Fintype.card (Space (E-1)) = 2^E ∧
        ∀ᶠ M : ℕ in atTop, Conclusions C Family.base Family.cost k (E-1) M := by
  obtain ⟨B,a,hb,ha,ha',h,hu,_⟩ := concrete_family k hk
  let C := Family.spread B a hb ha ha'
  have level : log (√(Family.base.variance 0 / C.variance 0)) = Family.cost*((k:ℝ)-1/2) := by
    rw [Family.base_var,show C.variance 0 = Family.target k from hu,Family.target_eq]
  refine ⟨B,a,hb,ha,ha',h,hu,fun E he => ⟨?_,conclusion h Family.cost_pos Family.cost_small k hk level _⟩⟩
  rw [space_card,Nat.sub_add_cancel he]

end SpectralReturn
