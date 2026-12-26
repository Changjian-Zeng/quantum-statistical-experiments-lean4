import QuantumCommon.IndexOrderCoverLocal

/-! Uniform lower bounds on each prescribed subset survive row-dependent
normalization. Only the number of subsets needs to be finite. -/

namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 550000

variable {E τ : Type} [Fintype E] [DecidableEq E] {K : E → Type}
    [∀ e, Fintype (K e)] [∀ e, DecidableEq (K e)]

omit [∀ e, DecidableEq (K e)] in
theorem indexOrder_total (P : ∀ e, Sq (K e)) (hp : ∀ e, (P e).PosSemidef)
    (ht : ∀ e, (P e).trace.re ≤ 1) (hn : ∃ e, (P e).trace.re = 1) :
    (blockDiagonal' P).trace.re ∈ Set.Ioc (0:ℝ) (Fintype.card E) := by
  rw [trace_blockDiagonal',Complex.re_sum]
  constructor
  · obtain ⟨e,he⟩ := hn
    exact Finset.sum_pos' (fun k _ => (Complex.nonneg_iff.mp (hp k).trace_nonneg).1)
      ⟨e,Finset.mem_univ _,by rw [he]; exact zero_lt_one⟩
  · simpa using Finset.sum_le_sum (s := Finset.univ) (f := fun e => (P e).trace.re)
      (g := fun _ => (1:ℝ)) (fun e _ => ht e)

private theorem indexOrder_normalize {I : Type} [Fintype I] {P : Sq I} (hp : P.PosSemidef)
    (ht : 0 < P.trace.re) : IsQuantumState (((P.trace.re)⁻¹:ℝ) • P) := by
  have he : P.trace = (P.trace.re : ℂ) :=
    Complex.ext rfl (Complex.nonneg_iff.mp hp.trace_nonneg).2.symm
  have hz : (P.trace.re : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  change IsQuantumState ((((P.trace.re)⁻¹:ℝ):ℂ) • P)
  refine ⟨hp.smul (by exact_mod_cast (inv_pos.mpr ht).le),?_⟩
  rw [trace_smul,smul_eq_mul,Complex.ofReal_inv]
  exact (congrArg (fun z => (P.trace.re : ℂ)⁻¹ * z) he).trans (inv_mul_cancel₀ hz)

theorem indexOrder_mass (P : ∀ e, Sq (K e)) (hp : ∀ e, (P e).PosSemidef)
    (ht : 0 < (blockDiagonal' P).trace.re) :
    IsQuantumState (((((blockDiagonal' P).trace.re)⁻¹:ℝ):ℂ) • blockDiagonal' P) :=
  indexOrder_normalize (indexOrder_sum_psd P hp) ht

private theorem indexOrder_lower {I : Type} [Fintype I] {P C : Sq I} {s t : ℝ}
    (hp : P.PosSemidef) (hc : (P-C).PosSemidef) (hs : 0 < s) (ht : s ≤ t) :
    ((((s⁻¹:ℝ):ℂ) • P) - (((t⁻¹:ℝ):ℂ) • C)).PosSemidef := by
  have ht' : 0 < t := hs.trans_le ht
  have h : 0 ≤ s⁻¹ - t⁻¹ := sub_nonneg.mpr ((inv_le_inv₀ ht' hs).mpr ht)
  have a := hp.smul (show (0:ℂ) ≤ ((s⁻¹-t⁻¹:ℝ):ℂ) by exact_mod_cast h)
  have b := hc.smul (show (0:ℂ) ≤ ((t⁻¹:ℝ):ℂ) by exact_mod_cast (inv_pos.mpr ht').le)
  have c := a.add b
  rwa [Complex.ofReal_sub,sub_smul,smul_sub,← add_sub_assoc,sub_add_cancel] at c

theorem indexOrder_slot (P : ∀ e, τ → Sq (K e)) (hp : ∀ e i, (P e i).PosSemidef)
    (ht : ∀ i, (blockDiagonal' (fun k => P k i)).trace.re ∈
      Set.Ioc (0:ℝ) (Fintype.card E)) (e : E) (S : Set τ)
    (hc : IndexCommon (fun i : S => P e i.val)) :
    IndexCommon (fun i : S =>
      ((((blockDiagonal' (fun k => P k i.val)).trace.re)⁻¹:ℝ):ℂ) •
        blockDiagonal' (fun k => P k i.val)) := by
  obtain ⟨C,hC,hpos,hbound⟩ := hc
  let L : ∀ k, Sq (K k) := Pi.single e C
  have hr : 0 < (Fintype.card E : ℝ)⁻¹ := inv_pos.mpr
    (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨e⟩))
  have hL (k : E) : (L k).PosSemidef := by
    by_cases hk : k = e
    · subst k
      simpa only [L,Pi.single_eq_same] using hC
    · rw [show L k = 0 by simp [L,Pi.single_eq_of_ne hk]]
      exact PosSemidef.zero
  refine ⟨(((Fintype.card E : ℝ)⁻¹:ℝ):ℂ) • blockDiagonal' L,
    (indexOrder_sum_psd L hL).smul (by exact_mod_cast hr.le),?_,?_⟩
  · rw [trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.ofReal_re,trace_blockDiagonal',Complex.re_sum]
    exact mul_pos hr (Finset.sum_pos' (fun k _ => (Complex.nonneg_iff.mp (hL k).trace_nonneg).1)
      ⟨e,Finset.mem_univ _,by simpa only [L,Pi.single_eq_same] using hpos⟩)
  · intro i
    refine indexOrder_lower (C := blockDiagonal' L)
      (indexOrder_sum_psd (fun k => P k i.val) (fun k => hp k i.val)) ?_ (ht i.val).1 (ht i.val).2
    rw [← blockDiagonal'_sub]
    apply indexOrder_sum_psd
    intro k
    rw [Pi.sub_apply]
    by_cases hk : k = e
    · subst k
      simpa only [L,Pi.single_eq_same] using hbound i
    · rw [show L k = 0 by simp [L,Pi.single_eq_of_ne hk],sub_zero]
      exact hp k i.val

end QuantumCommon
