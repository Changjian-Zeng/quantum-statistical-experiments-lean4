import QuantumCommon.AtEquiv
import QuantumCommon.AtReturnSwap
import QuantumCommon.AtReturnRead
import QuantumCommon.FcPowFiniteBlock
import QuantumCommon.MaskPrepareBase

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped Kronecker ComplexOrder MatrixOrder
set_option maxHeartbeats 1600000

variable {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq O} {a b : ℕ} {x y : ℝ}

theorem atReturn_ray_value {z : Fin 2 → I → ℂ} (hz : ∀ i, star (z i) ⬝ᵥ z i = 1)
    (hx : 0 < x) (he : ‖star (z 0) ⬝ᵥ z 1‖ = x) {u v : ℝ}
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    atValue (fun i => vecProj (z i)) u v = -2*log x := by
  have hr := atReturn_read (Z := fun i => vecProj (z i)) z (fun _ => rfl) hz hx he
  have h : ∃ X, AtRead (fun i => vecProj (z i)) X := ⟨_,hr⟩
  rw [atValue,dite_eq_left h]
  exact h.choose_spec.unique (fun i => jdGram_ray_state (hz i)) hr hu hv

theorem atReturn_ray_order {z : Fin 2 → I → ℂ} {w : Fin 2 → O → ℂ}
    (hz : ∀ i, star (z i) ⬝ᵥ z i = 1) (hw : ∀ i, star (w i) ⬝ᵥ w i = 1)
    (hx : 0 < x) (hy : 0 < y) (he : ‖star (z 0) ⬝ᵥ z 1‖ = x)
    (hf : ‖star (w 0) ⬝ᵥ w 1‖ = y) :
    AtOrder (fun i => vecProj (z i)) (fun i => vecProj (w i)) a b ↔ x^a ≤ y^b := by
  rw [← Real.log_le_log_iff (pow_pos hx a) (pow_pos hy b),log_pow,log_pow]
  constructor
  · intro h
    have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
    have hh := h _ _ h0 h0
    rw [atReturn_ray_value hz hx he h0 h0,atReturn_ray_value hw hy hf h0 h0] at hh
    linarith
  · intro h u v hu hv
    rw [atReturn_ray_value hz hx he hu hv,atReturn_ray_value hw hy hf hu hv]
    linarith

theorem atReturn_order (hx : 0 < x) (hx' : x ≤ 1) (hy : 0 < y) (hy' : y ≤ 1) :
    AtOrder (fun i => vecProj (jdGramRays x i)) (fun i => vecProj (jdGramRays y i)) a b
      ↔ x^a ≤ y^b := by
  refine atReturn_ray_order (fun i => by simp [jdGram_overlap hx.le hx'])
    (fun i => by simp [jdGram_overlap hy.le hy']) hx hy ?_ ?_
  · rw [jdGram_overlap hx.le hx',ite_eq_right (by decide),Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hx]
  · rw [jdGram_overlap hy.le hy',ite_eq_right (by decide),Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hy]

/-- With one orthogonal auxiliary pair the original input may be discarded. -/
theorem atReturn_zero_supply (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (Y i)) :
    JdSupply Z (fun i => vecProj (jdGramRays 0 i)) Y a b := by
  have he : (fun i => vecProj (jdGramRays 0 i)) = (letterState : Fin 2 → Sq (Fin 2)) := by
    funext i
    ext j k : 1
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [vecProj,vecMulVec_apply,jdGramRays,letterState,diagonal_apply]
  rw [he]
  intro c _
  refine ⟨1,one_pos,exact_trans (exact_drop _ _ (fun i => (fcBlock_state hz (c*1*a) i).2)) ?_⟩
  apply exact_trans (fcBlock_discard_one (fun i : Fin 2 => letter_state i) (m := 1) one_pos)
  apply (diagonal_exact_iff (fun i j : Fin 2 => if i = j then 1 else 0) _).mpr
  exact ⟨_,fcBlock_state hy (c*1*b),fun i => by simp [ite_smul]⟩

theorem atReturn_nonzero (hx : 0 < x) (hx' : x ≤ 1) :
    vecProj (jdGramRays x 0) * vecProj (jdGramRays x 1) ≠ 0 := by
  intro h
  have he : ‖star (jdGramRays x 0) ⬝ᵥ jdGramRays x 1‖ = x := by
    rw [jdGram_overlap hx.le hx',ite_eq_right (by decide),Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hx]
  have hz := congrArg Matrix.trace (atReturn_pureE _ _ he)
  have ht : (vecProj (jdGramRays x 0)).trace = 1 :=
    (jdGram_ray_state (by rw [jdGram_overlap hx.le hx',ite_eq_left rfl,Complex.ofReal_one])).2
  rw [h,Matrix.zero_mul,trace_zero,trace_smul,ht,smul_eq_mul,mul_one] at hz
  exact (show ((x^2:ℝ):ℂ) ≠ 0 by exact_mod_cast (pow_pos hx 2).ne') hz.symm

/-- Both row pairs have nonzero overlap. Only the auxiliary is orthogonal. -/
theorem atReturn_zero_check :
    let Z := fun i => vecProj (jdGramRays 1 i)
    let Y := fun i => vecProj (jdGramRays (1/2) i)
    (∀ i, IsQuantumState (Z i)) ∧ (∀ i, IsQuantumState (Y i)) ∧
    Z 0 = Z 1 ∧ Y 0 ≠ Y 1 ∧ Z 0 * Z 1 ≠ 0 ∧ Y 0 * Y 1 ≠ 0 ∧
    JdSupply Z (fun i => vecProj (jdGramRays 0 i)) Y 1 1 ∧ ¬ AtOrder Z Y 1 1 := by
  intro Z Y
  have hx : ∀ i, IsQuantumState (Z i) := fun i =>
    jdGram_ray_state (by simp [jdGram_overlap (t := (1:ℝ)) zero_le_one le_rfl])
  have hy : ∀ i, IsQuantumState (Y i) := fun i =>
    jdGram_ray_state (by rw [jdGram_overlap (t := 1/2) (by norm_num) (by norm_num),
      ite_eq_left rfl,Complex.ofReal_one])
  refine ⟨hx,hy,?_,?_,atReturn_nonzero one_pos le_rfl,atReturn_nonzero (by norm_num)
    (by norm_num),atReturn_zero_supply hx hy,?_⟩
  · simp [Z,jdGramRays]
  · intro h
    have he := congrArg (fun A : Sq (Fin 2) => A 0 0) h
    norm_num [Y,jdGramRays,vecProj,vecMulVec_apply] at he
  · intro h
    have hk := (atReturn_order (x := 1) (y := 1/2) one_pos le_rfl (by norm_num)
      (by norm_num)).mp h
    norm_num at hk

end QuantumCommon
