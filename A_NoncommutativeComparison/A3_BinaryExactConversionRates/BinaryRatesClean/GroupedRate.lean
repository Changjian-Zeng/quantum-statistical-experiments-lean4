import ArcResult

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq O}

def StrictAt (Z : Fin 2 → Sq I) (B : Fin 2 → Sq O) (R : ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → r < R → EventuallyFloor (plainBlocks Z B) r

theorem grouped_rate (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    StrictAt Z B ((b : ℝ)/a) ↔ FcAtLeastOne (fcBlock Z a) (fcBlock B b) := by
  have pa : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
  have pb : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  constructor
  · intro h r hr lt
    have l : r * (b : ℝ) / a < (b : ℝ) / a :=
      (div_lt_div_iff_of_pos_right pa).mpr (mul_lt_of_lt_one_left pb lt)
    obtain ⟨N,v⟩ := h _ (by positivity) l
    refine ⟨N, fun n hn => ?_⟩
    have t := v (n*a) (hn.trans (Nat.le_mul_of_pos_right n ha))
    have u : ⌊r*n⌋₊ * b ≤ ⌊r * (b : ℝ) / a * (↑(n*a) : ℝ)⌋₊ := by
      apply (Nat.le_floor_iff (by positivity)).mpr
      rw [Nat.cast_mul, Nat.cast_mul,
        show r * (b : ℝ) / a * (n * (a : ℝ)) = r * n * (b : ℝ) by field_simp]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) pb.le
    exact exact_trans (jdNest Z n a).1
      (exact_trans ((plain_stable Z B (fun i => (hz i).2) (fun i => (hy i).2)).down t u)
        (jdNest B ⌊r*n⌋₊ b).2)
  · intro h r hr lt
    exact WindowBridge.ungroup hz hy ha hb hr ((lt_div_iff₀ pa).mp lt) h

end ArcOrder
#print axioms ArcOrder.StrictAt
#print axioms ArcOrder.grouped_rate
