import QuantumCommon.FcPowFiniteBlock

/-! Row-dependent domination transfers tilted common mass. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder
set_option maxHeartbeats 1800000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {J : Finset (Fin 2)}

open Filter
variable {d : Fin 2 → ℝ} {u v c : ℝ}

theorem fcFits_tilt_trace (h : FcFits X Y (fun i => exp (-d i)))
    (he : u + d 1 = v + d 0) (hm : c ∈ commonTraces (X 0) (tiltRow (X 1) u)) :
    exp (-d 0) * c ∈ commonTraces (Y 0) (tiltRow (Y 1) v) := by
  obtain ⟨T,ht⟩ := h
  obtain ⟨Z,hz,h0,h1,hc⟩ := hm
  have hp := (exp_pos (-d 0)).le
  refine ⟨_,(T.apply_posSemidef hz).smul
    (show (0:ℂ) ≤ (exp (-d 0) : ℂ) by exact_mod_cast hp),
    loewnerLE_trans (loewnerLE_smul_of_nonneg hp (T.apply_loewnerLE h0)) (ht 0),?_,?_⟩
  · have hu := loewnerLE_smul_of_nonneg hp
      (T.apply_loewnerLE (show LoewnerLE Z (tiltRow (X 1) u) from h1))
    have hv := loewnerLE_smul_of_nonneg (exp_pos v).le (ht 1)
    rw [tiltRow,T.apply_smul,smul_smul,← Complex.ofReal_mul,← exp_add,
      show -d 0 + u = v + -d 1 by linarith,exp_add,Complex.ofReal_mul,← smul_smul] at hu
    exact loewnerLE_trans hu hv
  · rw [trace_smul,T.apply_trace,smul_eq_mul,Complex.re_ofReal_mul,hc]

omit [DecidableEq I] in
theorem fcTpow_state (hx : ∀ i, IsQuantumState (X i)) (n : ℕ) (i : Fin 2) :
    IsQuantumState (tpow (X i) n) :=
  ⟨tpow_psd (hx i).1 n,by rw [tpow_trace,(hx i).2,one_pow]⟩

theorem fcFits_repeat (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : FcFits X Y (fun i => exp (-d i))) (n : ℕ) :
    FcFits (fun i => tpow (X i) n) (fun i => tpow (Y i) n)
      (fun i => exp (-(n*d i))) := by
  induction n with
  | zero =>
    refine ⟨CPTPMap.id Unit,fun i => ?_⟩
    change LoewnerLE ((exp (-((0:ℕ)*d i)) : ℂ) • (CPTPMap.id Unit).apply (1 : Sq Unit)) 1
    rw [Nat.cast_zero,zero_mul,neg_zero,exp_zero,Complex.ofReal_one,one_smul,CPTPMap.id_apply]
    exact loewnerLE_refl _
  | succ n ih =>
    have hg := fcFits_kron hx (fcTpow_state hy n) h ih (fun i => (exp_pos _).le)
    rw [show (fun i => exp (-(↑(n+1:ℕ)*d i))) =
        (fun i => exp (-d i) * exp (-(n*d i))) by
          funext i
          rw [← exp_add,Nat.cast_succ]
          congr 1
          ring]
    exact hg

theorem fcFits_tilt_max (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : FcFits X Y (fun i => exp (-d i))) (he : u + d 1 = v + d 0) (n : ℕ) :
    exp (-d 0)^n * maximalMass (X 0) (tiltRow (X 1) u) n ≤
      maximalMass (Y 0) (tiltRow (Y 1) v) n := by
  have hm := (common_trace_max (tpow_psd (hx 0).1 n)
    (tpow_psd (tiltRow_psd (hx 1).1 u) n)).1
  rw [tiltRow_tpow] at hm
  have hl := fcFits_tilt_trace (d := fun i => n*d i) (fcFits_repeat hx hy h n)
    (u := n*u) (v := n*v) (by rw [← mul_add,← mul_add,he]) hm
  apply (common_trace_max (tpow_psd (hy 0).1 n)
    (tpow_psd (tiltRow_psd (hy 1).1 v) n)).2
  rw [← exp_nat_mul,mul_neg,maximalMass,tiltRow_tpow,tiltRow_tpow]
  exact hl

end QuantumCommon
