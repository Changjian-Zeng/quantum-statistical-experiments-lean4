import AngleFinite
import AngleSupport

noncomputable section
namespace AngleExtension
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture FlagPowers Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1750000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {S T U V G H : Matrix O O ℂ} {s C : ℝ}

instance : DecidableEq Disk := Classical.decEq _

def mark (x y : Disk) : ℝ := if x = y then 1 else 0

theorem mark_pos (x y : Disk) : 0 ≤ mark x y := by unfold mark; split <;> norm_num

def probe (x : Disk) (G H : Matrix O O ℂ) : Signal O := fun y => mark y x • (G,H)

theorem probe_mass {G H : Matrix O O ℂ} (t : G.trace.re + H.trace.re = 1)
    (x y : Disk) : mass y (probe x G H) = mark y x := by
  simp only [mass_apply,probe,Prod.smul_fst,Prod.smul_snd,trace_smul,
    Complex.real_smul,Complex.re_ofReal_mul,← mul_add,t,mul_one]

theorem probe_mem {σ : Finset Disk} {x : Disk} (p : x ∈ σ)
    (g : G.PosSemidef) (h : H.PosSemidef) (t : G.trace.re + H.trace.re = 1) :
    probe x G H ∈ cap (total σ) 1 := by
  refine ⟨fun y => ⟨smul_nonneg (mark_pos y x) g.nonneg,smul_nonneg (mark_pos y x) h.nonneg⟩,
    ?_,fun y => ?_⟩
  · simp [total_apply,probe_mass t,mark,p]
  rw [probe_mass t,mark]
  split <;> norm_num

def incoming (u : Trial X Y S T) (x : Disk) (s : ℝ) (A : u.R → Matrix O O ℂ) :=
  ∑ r, (mark (u.dst r) x * exp (s*u.move r)) • A r

theorem incoming_pos (u : Trial X Y S T) (x : Disk) (s : ℝ) {A : u.R → Matrix O O ℂ}
    (p : ∀ r, (A r).PosSemidef) : (incoming u x s A).PosSemidef :=
  (Finset.sum_nonneg fun r _ =>
    smul_nonneg (mul_nonneg (mark_pos _ _) (exp_pos _).le) (p r).nonneg).posSemidef

theorem flow_probe (u : Trial X Y S T) (x : Disk) (s C : ℝ)
    (t : G.trace.re + H.trace.re = 1) :
    flow s C u (probe x G H) = (G*incoming u x s u.A).trace.re +
      (H*incoming u x (s-1) u.B).trace.re - C * mark u.src x := by
  rw [flow_apply,probe_mass t]
  simp only [incoming,probe,Prod.smul_fst,Prod.smul_snd,Matrix.mul_sum,trace_sum,
    Complex.re_sum,Matrix.smul_mul,Matrix.mul_smul,trace_smul,Complex.real_smul,
    Complex.re_ofReal_mul,Finset.sum_add_distrib,mul_assoc,mul_left_comm]

variable {J : Type} [Fintype J]
def weight (u : J → Trial X Y S T) (w : J → ℝ) (x : Disk) :=
  ∑ j, w j * mark (u j).src x

def arrival (u : J → Trial X Y S T) (w : J → ℝ) (x : Disk) (s : ℝ)
    (A : (j : J) → (u j).R → Matrix O O ℂ) := ∑ j, w j • incoming (u j) x s (A j)

theorem arrival_pos (u : J → Trial X Y S T) {w : J → ℝ} (p : ∀ j, 0 ≤ w j)
    (x : Disk) (s : ℝ) {A : (j : J) → (u j).R → Matrix O O ℂ}
    (a : ∀ j r, (A j r).PosSemidef) : (arrival u w x s A).PosSemidef :=
  (Finset.sum_nonneg fun j _ => smul_nonneg (p j) (incoming_pos _ _ _ (a j)).nonneg).posSemidef

theorem probe_formula (u : J → Trial X Y S T) (w : J → ℝ) (x : Disk) (s C : ℝ)
    (t : G.trace.re + H.trace.re = 1) :
    ∑ j, w j * flow s C (u j) (probe x G H) =
      (G*arrival u w x s (fun j => (u j).A)).trace.re +
      (H*arrival u w x (s-1) (fun j => (u j).B)).trace.re - C * weight u w x := by
  simp only [flow_probe _ _ _ _ t,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    arrival,weight,Matrix.mul_sum,trace_sum,Complex.re_sum,Matrix.mul_smul,trace_smul,
    Complex.real_smul,Complex.re_ofReal_mul,Finset.mul_sum,mul_left_comm C]

theorem test_matrix (a : U.PosSemidef) (c : 0 < C)
    (k : ∀ G : Matrix O O ℂ, G.PosSemidef → G.trace.re = 1 → (G*U).trace.re < C) :
    U ≤ C • (1 : Matrix O O ℂ) := by
  have h := (PosSemidef.one : (1 : Matrix O O ℂ).PosSemidef).smul c.le
  apply sub_nonneg.mp
  apply PosSemidef.nonneg
  refine PosSemidef.of_dotProduct_mulVec_nonneg (h.isHermitian.sub a.isHermitian) ?_
  intro v
  let P := vecMulVec v (star v)
  have hp : P.PosSemidef := posSemidef_vecMulVec_self_star v
  have q := Complex.nonneg_iff.mp hp.trace_nonneg
  have e : (P*U).trace.re ≤ C * P.trace.re := by
    rcases q.1.eq_or_lt with z|p
    · have u := hp.trace_eq_zero_iff.mp (Complex.ext z.symm q.2.symm)
      simp [u]
    have l := k (P.trace.re⁻¹ • P) (hp.smul (inv_pos.mpr p).le)
      (by rw [trace_smul,Complex.real_smul,Complex.re_ofReal_mul,inv_mul_cancel₀ p.ne'])
    rw [scalar_trace,inv_mul_lt_iff₀ p,mul_comm] at l
    exact l.le
  have t : 0 ≤ ((C • (1 : Matrix O O ℂ)-U)*P).trace := by
    rw [trace_mul_comm,Matrix.mul_sub,trace_sub,sub_nonneg]
    apply Complex.le_def.mpr
    refine ⟨?_,(Complex.nonneg_iff.mp (trace_product hp a)).2.symm.trans
      (Complex.nonneg_iff.mp (trace_product hp h)).2⟩
    rwa [Matrix.mul_smul,Matrix.mul_one,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
  rw [show P = vecMulVec v (star v) from rfl,mul_vecMulVec,trace_vecMulVec,dotProduct_comm] at t
  exact t

end AngleExtension
