import SpectralReturn.Bit
import SpectralReturn.Grid

noncomputable section
namespace SpectralReturn
open Real Filter Topology LatticeReturn BlockDiagMemory Matrix
open scoped Kronecker
set_option maxHeartbeats 1200000

def Space : ℕ → Type := Nat.rec (Fin 2) (fun _ T => T × Fin 2)

instance spaceFinite (n : ℕ) : Fintype (Space n) :=
  Nat.rec (motive := fun e => Fintype (Space e))
    (inferInstanceAs (Fintype (Fin 2)))
    (fun e h => by
      letI : Fintype (Space e) := h
      exact inferInstanceAs (Fintype (Space e × Fin 2))) n

instance spaceDecidable (n : ℕ) : DecidableEq (Space n) :=
  Nat.rec (motive := fun e => DecidableEq (Space e))
    (inferInstanceAs (DecidableEq (Fin 2)))
    (fun e h => by
      letI : DecidableEq (Space e) := h
      exact inferInstanceAs (DecidableEq (Space e × Fin 2))) n

def factors : (e : ℕ) → ℝ → Fin 2 → Spec (Space e)
  | 0, q, i => bit q i
  | e+1, q, i => (factors e q i).join (bit (q*((e+2:ℕ):ℝ)) i)

def profile : ℕ → ℝ → Step
  | 0, q => lawBit q
  | e+1, q => grid (profile e q) (lawBit (q*((e+2:ℕ):ℝ))) 1 (e+2) (Or.inl rfl)

def cost : ℕ → ℝ → ℝ
  | 0, q => bitCost q
  | e+1, q => cost e q + bitCost (q*((e+2:ℕ):ℝ))

theorem factors_chart (e : ℕ) (q : ℝ) :
    Chart (factors e q 0) (factors e q 1) (profile e q) q (cost e q) := by
  induction e with
  | zero => exact bit_chart q
  | succ e ih =>
    exact Chart.join (q:=q) 1 (e+2) (Or.inl rfl)
      (by simpa using ih : Chart (factors e q 0) (factors e q 1) (profile e q)
        (q*(1:ℕ)) (cost e q)) (bit_chart (q*((e+2:ℕ):ℝ)))

theorem factors_state (e : ℕ) (q : ℝ) (i : Fin 2) :
    IsFaithfulState (factors e q i).op := by
  induction e with
  | zero => exact bit_state q i
  | succ e ih =>
    change IsFaithfulState ((factors e q i).join (bit (q*((e+2:ℕ):ℝ)) i)).op
    rw [Spec.join_op]
    have hb := bit_state (q*((e+2:ℕ):ℝ)) i
    exact ⟨ih.1.kronecker hb.1,by rw [trace_kronecker,ih.2,hb.2,one_mul]⟩

theorem tensor_ne {I O : Type} [Fintype I] [Fintype O] {X Y : Matrix I I ℂ}
    {A B : Matrix O O ℂ} (ne : ¬Commute X Y) (hov : (A*B).trace ≠ 0) :
    ¬Commute (X ⊗ₖ A) (Y ⊗ₖ B) := by
  intro h
  have eq := h.eq
  rw [← mul_kronecker_mul,← mul_kronecker_mul] at eq
  apply ne
  change X * Y = Y * X
  ext i j
  have e := congrArg (fun M => ∑ k, M (i,k) (j,k)) eq
  simp only [kronecker_apply,← Finset.mul_sum] at e
  change (X*Y) i j * (A*B).trace = (Y*X) i j * (B*A).trace at e
  rw [trace_mul_comm B] at e
  exact mul_right_cancel₀ hov e

theorem factors_ne (e : ℕ) {q : ℝ} (hq : 0 < q) :
    ¬Commute (factors e q 0).op (factors e q 1).op := by
  induction e with
  | zero => exact bit_ne hq
  | succ e ih =>
    let z := q*((e+2:ℕ):ℝ)
    change ¬Commute ((factors e q 0).join (bit z 0)).op ((factors e q 1).join (bit z 1)).op
    rw [Spec.join_op,Spec.join_op]
    apply tensor_ne ih
    have ht := QuantumCommon.faithful_overlap (bit_state z 0) (bit_state z 1).isQuantumState
    intro eq
    rw [eq,Complex.zero_re] at ht
    exact lt_irrefl _ ht

theorem cost_limit (e : ℕ) : Tendsto (cost e) (𝓝 0) (𝓝 0) := by
  induction e with
  | zero => exact bit_limit
  | succ e ih =>
    have h : Tendsto (fun q : ℝ => q*((e+2:ℕ):ℝ)) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id : Tendsto (fun q : ℝ => q) (𝓝 0) (𝓝 0)).mul_const ((e+2:ℕ):ℝ)
    change Tendsto (fun q => cost (e+1) q) (𝓝 0) (𝓝 0)
    simpa only [cost,Function.comp_apply,zero_add] using ih.add (bit_limit.comp h)

theorem var_limit (e : ℕ) :
    Tendsto (fun q => q^2*(profile e q).variance 0) (𝓝 0) (𝓝 0) := by
  have bit_small (a : ℝ) :
      Tendsto (fun q : ℝ => q^2*(lawBit (q*a)).variance 0) (𝓝 0) (𝓝 0) := by
    have h : Tendsto (fun q : ℝ => q^2) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id : Tendsto (fun q : ℝ => q) (𝓝 0) (𝓝 0)).pow 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun q => mul_nonneg (sq_nonneg q) ((lawBit (q*a)).variance_pos 0).le) ?_
    exact fun q => mul_le_of_le_one_right (sq_nonneg q) (bit_var _)
  induction e with
  | zero => simpa only [profile,mul_one] using bit_small 1
  | succ e ih =>
    have h := ih.add ((bit_small ((e+2:ℕ):ℝ)).mul_const (((e+2:ℕ):ℝ)^2))
    simp only [profile,grid_var,Nat.cast_one,one_pow,one_mul,mul_add]
    simpa only [zero_mul,mul_zero,zero_add,add_zero,mul_assoc,mul_comm,mul_left_comm] using h

end SpectralReturn
