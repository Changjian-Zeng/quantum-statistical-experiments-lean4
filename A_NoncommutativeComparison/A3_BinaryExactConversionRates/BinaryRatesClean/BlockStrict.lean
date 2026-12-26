import StrictClosure

noncomputable section
namespace ArcOrder
open QuantumCommon QCert BlockDiagMemory Filter

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq O}
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i)) {R : ℝ}

theorem strict_multiples (p : StrictAt Z B R) {a b : ℕ} (ha : 0 < a)
    (lt : (b : ℝ)/a < R) :
    ∀ᶠ k : ℕ in atTop, plainBlocks Z B (a*k) (b*k) := by
  obtain ⟨N,f⟩ := p _ (by positivity : 0 ≤ (b : ℝ)/a) lt
  filter_upwards [eventually_ge_atTop N] with k hk
  have e := f (a*k) (hk.trans (Nat.le_mul_of_pos_left k ha))
  have pa : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
  have z : (b : ℝ)/a * (↑(a*k) : ℝ) = (↑(b*k) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul]
    field_simp
  rwa [z, Nat.floor_natCast] at e

include hz hy

theorem strict_ratios :
    StrictAt Z B R ↔ ∀ a b : ℕ, 0 < a → 0 < b → (b : ℝ)/a < R →
      ∃ k : ℕ, 0 < k ∧ plainBlocks Z B (a*k) (b*k) := by
  constructor
  · intro p a b ha _ lt
    exact ((eventually_gt_atTop 0).and (strict_multiples p ha lt)).exists
  · intro p r hr lt
    obtain ⟨a,b,ha,hb,lo,hi⟩ := JointGrid.rate_pair hr lt
    have pa : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
    obtain ⟨k,hk,f⟩ := p a b ha hb ((div_lt_iff₀ pa).mpr hi)
    have st := plain_stable Z B (fun i => (hz i).2) (fun i => (hy i).2)
    apply eventual_of_better_block st (Nat.mul_pos ha hk) f hr
    have pk : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    rw [Nat.cast_mul, Nat.cast_mul]
    exact (lt_div_iff₀ (mul_pos pa pk)).mpr (by
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right lo pk)

theorem strict_ratio_tail :
    StrictAt Z B R ↔ ∀ a b : ℕ, 0 < a → 0 < b → (b : ℝ)/a < R →
      ∀ᶠ k : ℕ in atTop, plainBlocks Z B (a*k) (b*k) := by
  constructor
  · exact fun h _ _ ha _ lt => strict_multiples h ha lt
  · intro h
    refine (strict_ratios hz hy).mpr ?_
    intro a b ha hb lt
    exact ((eventually_gt_atTop 0).and (h a b ha hb lt)).exists

end ArcOrder
#print axioms ArcOrder.strict_multiples
#print axioms ArcOrder.strict_ratios
#print axioms ArcOrder.strict_ratio_tail
