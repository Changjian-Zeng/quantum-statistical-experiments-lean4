import PhysicalRate
noncomputable section
namespace WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 3000000

variable {E W O F U L : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    [Fintype W] [DecidableEq W] [Fintype O] [DecidableEq O] [Fintype F] [DecidableEq F]
    [Fintype U] [DecidableEq U] [Fintype L]

def uniformState (E : Type) [Fintype E] [DecidableEq E] : Sq E :=
  ((Fintype.card E : ℝ)⁻¹) • (1:Sq E)

theorem uniform_valid : IsQuantumState (uniformState E) := by
  have ne : (Fintype.card E : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨(Matrix.PosSemidef.one).smul (show 0 ≤ (Fintype.card E : ℝ)⁻¹ by positivity),?_⟩
  rw [uniformState, trace_smul,trace_one,← Complex.coe_smul,smul_eq_mul,
    Complex.ofReal_inv,Complex.ofReal_natCast,inv_mul_cancel₀ ne]

omit [DecidableEq W] in
theorem with_uniform {A : Sq W} (h : IsQuantumState A) :
    IsQuantumState (A ⊗ₖ uniformState E) :=
  ⟨h.1.kronecker uniform_valid.1, by rw [trace_kronecker,h.2,uniform_valid.2,one_mul]⟩

omit [Nonempty E] [DecidableEq W] [DecidableEq O] [Fintype O] [Fintype F] [DecidableEq F] in
theorem stack_mul (P : Matrix O W ℂ) (K : E → Matrix W F ℂ) :
    (P ⊗ₖ (1 : Sq E)) * winPsiStack K = winPsiStack (fun e => P * K e) := by
  ext ⟨i,e⟩ j : 1
  simp [Matrix.mul_apply, Fintype.sum_prod_type, winPsiStack, Matrix.one_apply, mul_ite, ite_mul]

omit [Nonempty E] [DecidableEq W] [Fintype L] [Fintype F] [DecidableEq F] in
theorem stack_effect (K : E → Matrix W F ℂ) (Q : L → Sq W) (j : L) :
    effect (winPsiStack K) (fun i => Q i ⊗ₖ (1:Sq E)) j =
      ∑ e, (K e)ᴴ * Q j * K e := by
  unfold effect
  rw [Matrix.mul_assoc,stack_mul]
  ext i l : 1
  simp only [Matrix.sum_apply,Matrix.mul_assoc,Matrix.mul_apply,winPsiStack,of_apply,
    conjTranspose_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm]

omit [Nonempty E] [DecidableEq E] [DecidableEq O] [Fintype F] in
theorem common_isometry (D : Matrix O U ℂ) (K : E → Matrix U F ℂ) (hd : Dᴴ*D = 1)
    (hk : ∑ e, (K e)ᴴ*K e = 1) :
    (winPsiStack (fun e => D * K e))ᴴ * winPsiStack (fun e => D * K e) = 1 := by
  rw [winPsiStack_gram]
  simpa only [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Dᴴ,hd,Matrix.one_mul] using
    (show ∑ e, (K e)ᴴ*(1:Sq U)*K e = 1 by simpa using hk)

theorem uniform_spectrum {A : Sq W} {w : L → ℝ} {Q : L → Sq W} (h : AtSpectrum A w Q)
    (hq : ∑ j, Q j = 1) :
    AtSpectrum (A ⊗ₖ uniformState E) (fun j => w j / Fintype.card E)
      (fun j => Q j ⊗ₖ (1:Sq E)) ∧ (∑ j, Q j ⊗ₖ (1:Sq E)) = 1 := by
  have ep : (0:ℝ) < Fintype.card E := by positivity
  have sum_kronecker (g : L → Sq W) : (∑ i, g i) ⊗ₖ (1:Sq E) = ∑ i, g i ⊗ₖ (1:Sq E) := by
    ext ⟨a,b⟩ ⟨c,d⟩ : 1
    simp [Matrix.sum_apply,Finset.sum_mul]
  refine ⟨⟨fun j => div_pos (h.pos j) ep,fun i j e => h.inj ((div_left_inj₀ ep.ne').mp e),
    ?_,?_,?_,?_,?_⟩,?_⟩
  · intro i
    rw [Matrix.IsHermitian,conjTranspose_kronecker, (h.herm i).eq,conjTranspose_one]
  · intro i
    rw [← mul_kronecker_mul,h.idem, Matrix.one_mul]
  · intro i e
    apply h.ne i
    let u : E := Classical.arbitrary _
    ext a b : 1
    simpa using congrArg (fun M : Sq (W × E) => M (a,u) (b,u)) e
  · intro i j ne
    rw [← mul_kronecker_mul,h.orth i j ne,zero_kronecker]
  · rw [uniformState,kronecker_smul,← h.expand, sum_kronecker, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_kronecker,Complex.coe_smul,Complex.coe_smul,smul_smul,div_eq_mul_inv,mul_comm]
  · rw [← sum_kronecker,hq,one_kronecker_one]

omit [DecidableEq W] [Fintype F] [DecidableEq F] in
theorem environment_order (K : E → Matrix W F ℂ) (Q : L → Sq W)
    (w : L → ℝ) (hw : ∀ j, 0 < w j) (t s : ℝ) :
    exp (-s*(t + log (Fintype.card E))) •
      powerSum (effect (winPsiStack K) (fun j => Q j ⊗ₖ (1:Sq E)))
        (fun j => w j / Fintype.card E) s =
    exp (-s*t) • powerSum (fun j => ∑ e, (K e)ᴴ * Q j * K e) w s := by
  have ep : (0:ℝ) < Fintype.card E := by positivity
  rw [powerSum,powerSum,Finset.smul_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [stack_effect,smul_smul,smul_smul,rpow_def_of_pos (div_pos (hw i) ep),
    rpow_def_of_pos (hw i),log_div (hw i).ne' ep.ne',← exp_add,← exp_add]
  congr 2
  ring

end WindowBridge
#print axioms WindowBridge.uniformState
#print axioms WindowBridge.uniform_valid
#print axioms WindowBridge.with_uniform
#print axioms WindowBridge.stack_mul
#print axioms WindowBridge.stack_effect
#print axioms WindowBridge.common_isometry
#print axioms WindowBridge.uniform_spectrum
#print axioms WindowBridge.environment_order
