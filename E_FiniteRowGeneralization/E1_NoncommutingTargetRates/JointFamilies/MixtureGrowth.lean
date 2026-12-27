import RowRemainders

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

variable {I G ι : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Y : ι → Sq I} {S σ : Sq I} {b g x y : ℝ} {n t : ℕ}

namespace RowEmission

omit [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G] in
theorem split_coefficient (A T : Sq I) (C V : Sq G) (x y : ℝ) :
    ((A - (1-x) • T) ⊗ₖ V) + ((A-T) ⊗ₖ (C-V)) +
      (T ⊗ₖ (C - (1-y) • V)) = (A ⊗ₖ C) - (1-(x+y)) • (T ⊗ₖ V) := by
  ext i j : 1
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,kroneckerMap_apply,
    Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_add]
  ring

/-- Concatenating two groups adds their available coefficients of the
all-retained word. Each of the three summands needs one fewer input copy. -/
theorem remainder_join (hy : ∀ i, IsQuantumState (Y i))
    (p : Remainder Y S n x) (z : Remainder Y S n 0)
    (q : Remainder Y S t y) (w : Remainder Y S t 0) :
    Remainder Y S (n+(t+1)) (x+y) := by
  unfold Remainder at *
  simp only [sub_zero,one_smul] at z w
  have l := p.kron (retain Y (t+1))
  have m := (z.pad hy).kron w
  have r := (retain Y (n+1)).kron q
  rw [show n+1+t = n+(t+1) by omega] at m r
  have f := (l.add m).add r
  rw [show n+(t+1)+1 = (n+1)+(t+1) by omega]
  refine (f.rearrange (splitWord I (n+1) (t+1))).congr ?_
  intro i
  rw [split_coefficient,tensor_split (Y i + S) (n+1) (t+1),tensor_split (Y i) (n+1) (t+1)]
  rfl

theorem remainder_groups (hy : ∀ i, IsQuantumState (Y i))
    (q : Remainder Y S t y) (w : Remainder Y S t 0) (k : ℕ) :
    Remainder Y S (k*(t+1)+t) (((k:ℝ)+1)*y) ∧ Remainder Y S (k*(t+1)+t) 0 := by
  induction k with
  | zero => simpa using And.intro q w
  | succ k ih =>
    rw [Nat.succ_mul,show k*(t+1)+(t+1)+t = k*(t+1)+t+(t+1) by omega,
      Nat.cast_succ,show (((k:ℝ)+1)+1)*y = ((k:ℝ)+1)*y+y by ring]
    exact ⟨remainder_join hy ih.1 ih.2 q w,by simpa using remainder_join hy ih.2 ih.2 w w⟩

theorem remainder_unit (hy : ∀ i, IsQuantumState (Y i))
    (start : ∃ u > (0:ℝ), ∀ c ∈ Set.Icc (0:ℝ) u, Remainder Y S t c) :
    ∃ n : ℕ, 0 < n ∧ RowEmission Y n (fun i => tensorPowerMat (Y i + S) (n+1)) := by
  obtain ⟨u,hu,h⟩ := start
  obtain ⟨k,hk⟩ := exists_nat_gt (1/u)
  have hk' : 0 < k := by exact_mod_cast (one_div_pos.mpr hu).trans hk
  have pk : (0:ℝ) < (k:ℝ)+1 := by positivity
  have l : 1/u ≤ (k:ℝ)+1 := hk.le.trans (le_add_of_nonneg_right zero_le_one)
  have p : 1/((k:ℝ)+1) ≤ u := (div_le_iff₀ pk).mpr
    (((div_le_iff₀ hu).mp l).trans_eq (mul_comm _ _))
  have f := (remainder_groups hy (h _ ⟨by positivity,p⟩) (h 0 ⟨le_rfl,hu.le⟩) k).1
  unfold Remainder at f
  rw [mul_one_div,div_self pk.ne',sub_self] at f
  refine ⟨k*(t+1)+t,by positivity,?_⟩
  exact f.congr fun _ => by simp

end RowEmission

omit [DecidableEq I] in
theorem mixture_state {T : Sq I} (ht : IsQuantumState T) (hs : IsQuantumState σ)
    (hb : b ∈ Set.Ioo (0:ℝ) 1) : IsQuantumState (b • T + (1-b) • σ) := by
  refine ⟨(ht.1.smul hb.1.le).add (hs.1.smul (sub_nonneg.mpr hb.2.le)),?_⟩
  rw [trace_add,trace_smul,trace_smul,ht.2,hs.2,← add_smul,show b+(1-b) = 1 by ring,one_smul]

/-- A single preparation of a small mixture with the next tensor power
gives an exact gain of one copy for every strict mixture with the same reset state. -/
theorem mixture_growth (hy : ∀ i, IsQuantumState (Y i)) (hs : IsQuantumState σ)
    (hb : b ∈ Set.Ioo (0:ℝ) 1) (t : ℕ) (hg : g ∈ Set.Ioo (0:ℝ) 1)
    (step : Exact (fun i => tensorPowerMat (Y i) t)
      (fun i => g • tensorPowerMat (Y i) (t+1) + (1-g) • tensorPowerMat σ (t+1))) :
    ∃ n : ℕ, 0 < n ∧ plainBlocks Y (fun i => b • Y i + (1-b) • σ) n (n+1) := by
  have hr := div_pos (sub_pos.mpr hb.2) hb.1
  obtain ⟨n,hn,f⟩ := RowEmission.remainder_unit hy
    (RowEmission.remainder_start hy hs hr t hg step)
  refine ⟨n,hn,RowEmission.finish hy (fun i => mixture_state (hy i) hs hb) ?_⟩
  refine (f.scale (pow_nonneg hb.1.le (n+1))).congr ?_
  intro i
  rw [← RowEmission.power_scale,smul_add,smul_smul,mul_div_cancel₀ _ hb.1.ne']

end QuantumCommon
