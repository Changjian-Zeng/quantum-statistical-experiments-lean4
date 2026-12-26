import QuantumCommon.FcOneEmpty

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I : Type} [Fintype I] [DecidableEq I] {X : Fin 2 → Sq I}
  {p : Fin 2 → ℝ}

/-- A single readout with possibly different miss probabilities. -/
theorem jdRepair_control (hx : ∀ i, IsQuantumState (X i)) (p : Fin 2 → ℝ) :
    Exact (fun i => X i ⊗ₖ ternary (p 0) (p 1) i) (fcRows X p) := by
  obtain ⟨T,hT⟩ := mean_push_channel (fcLeft I (Fin 2)) fcLeft_iso
  let R (i : Fin 2) := fcRight I (Fin 2) * letterState i * (fcRight I (Fin 2))ᴴ
  have hr (i) : IsQuantumState (R i) :=
    fcEmbed_state (V := fcRight I (Fin 2)) fcRight_iso (letter_state i)
  obtain ⟨U,hU⟩ := constant_state_channel I _ (hr 0)
  obtain ⟨V,hV⟩ := constant_state_channel I _ (hr 1)
  obtain ⟨L,hL⟩ := controlled_channel ![U,T,V]
  let w : Fin 2 → Fin 3 → ℝ := ![![1-p 0,p 0,0],![0,p 1,1-p 1]]
  have he (i : Fin 2) : ternary (p 0) (p 1) i = diagLaw (w i) := by
    fin_cases i <;> change diagonal _ = diagonal _ <;> congr 1 <;> funext j <;>
      fin_cases j <;> simp [w]
  refine ⟨L,fun i => ?_⟩
  dsimp only
  rw [he,hL,fcRows_split]
  fin_cases i <;> simp [Fin.sum_univ_succ,w,hT,hU,hV,(hx 0).2,(hx 1).2,R,add_comm] <;>
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] <;> simp

/-- Read only the final register. -/
theorem jdRepair_one (hx : ∀ i, IsQuantumState (X i))
    (h : Exact X (ternary (p 0) (p 1))) (n : ℕ) :
    Exact (fcBlock X (n+1)) (fcRows (fcBlock X n) p) := by
  apply exact_trans _ (jdRepair_control (fcBlock_state hx n) p)
  obtain ⟨T,hT⟩ := exact_kron (exact_id (fcBlock X n)) (exact_trans (single_copy_out X) h)
  refine ⟨relabel (splitWord I n 1) (Equiv.refl _) T, fun i => ?_⟩
  dsimp only [fcBlock] at hT ⊢
  rw [tensor_split, relabel_apply, hT]
  rfl

/-- The first group remains available exactly on a joint miss. -/
theorem jdRepair_read (hx : ∀ i, IsQuantumState (X i))
    (h : Exact X (ternary (p 0) (p 1))) (n j : ℕ) :
    Exact (fcBlock X (n+j)) (fcRows (fcBlock X n) (fun i => p i ^ j)) := by
  let D := (Fin n → I)
  let R (i : Fin 2) := fcRight D (Fin 2) * letterState i * (fcRight D (Fin 2))ᴴ
  have hr (i) : IsQuantumState (R i) :=
    fcEmbed_state (V := fcRight D (Fin 2)) fcRight_iso (letter_state i)
  induction j with
  | zero =>
    obtain ⟨T,hT⟩ := mean_push_channel (fcLeft D (Fin 2)) fcLeft_iso
    refine ⟨T,fun i => ?_⟩
    rw [hT,fcRows_split]
    simp [D]
  | succ j ih =>
    obtain ⟨T,hT⟩ := ih
    obtain ⟨U,hU⟩ := fcRows_extend T R hr (fcBlock X (n+j)) p
    refine exact_trans (jdRepair_one (p := p) hx h (n+j)) ⟨U,fun i => ?_⟩
    rw [hU,hT,fcRows_split,fcRows_split]
    dsimp only [R,D]
    simp only [pow_succ,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
    module

end QuantumCommon
