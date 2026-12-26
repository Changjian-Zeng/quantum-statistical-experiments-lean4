import JointSupport
import JointIsometry
import JointTransfer
import PulseMemory

noncomputable section
namespace LieMemory
open Matrix BlockDiagMemory QuantumCommon
open scoped MatrixOrder ComplexOrder Kronecker

variable {h d k n m r e f : ℕ} {X : Fin h → Space d} {Z : Fin h → Space k}
  {aux : Bool}

theorem equivalent_feasible (xz : Exact X Z) (zx : Exact Z X) :
    Feasible aux X n m r ↔ Feasible aux Z n m r :=
  ⟨fun g => cross_transfer zx xz g,fun g => cross_transfer xz zx g⟩

theorem equivalent_cost (xz : Exact X Z) (zx : Exact Z X) (aux : Bool) (n m : ℕ) :
    cost aux X n m = cost aux Z n m := by
  apply congrArg sInf
  exact Set.ext fun _ => equivalent_feasible xz zx

theorem equivalent_uniform (xz : Exact X Z) (zx : Exact Z X) (h : Uniform Z aux e) :
    Uniform X aux e := by
  obtain ⟨c,C,hc,hC,hh⟩ := h
  refine ⟨c,C,hc,hC,fun n m hmn => ?_⟩
  rw [equivalent_cost xz zx]
  exact hh n m hmn

theorem shared_memory (hx : ∀ i, IsQuantumState (X i)) (a : Fin h)
    (hs : ∀ i, LinearMap.range (X i).mulVecLin = LinearMap.range (X a).mulVecLin) :
    ∃ (k : ℕ) (J : Matrix (Fin d) (Fin k) ℂ) (Z : Fin h → Space k),
      Jᴴ * J = 1 ∧ k = (X a).rank ∧ (∀ i, IsFaithfulState (Z i)) ∧
      (∀ i, X i = J * Z i * Jᴴ) ∧
      (∀ aux n m, cost aux X n m = cost aux Z n m) ∧
      ∀ aux, Uniform X aux (exponent Z a) := by
  obtain ⟨k,J,Z,hj,dim,hz,rep⟩ := shared_frame hx a hs
  obtain ⟨xz,zx⟩ := frame_exact hj hz a rep
  exact ⟨k,J,Z,hj,dim,hz,rep,equivalent_cost xz zx,
    fun aux => equivalent_uniform xz zx (faithful_memory hz a aux)⟩

theorem uniform_degree_le (u : Uniform X aux e) (v : Uniform X aux f) : e ≤ f := by
  obtain ⟨c,_,hc,_,lo⟩ := bounded_loss u 0
  obtain ⟨_,C,_,_,hi⟩ := bounded_loss v 0
  by_contra! hgt
  obtain ⟨n,hn⟩ := exists_nat_gt (C/c)
  have b := (lo n n le_rfl (Nat.sub_self _).le).1.trans (hi n n le_rfl (Nat.sub_self _).le).2
  have t : 1 ≤ (n:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have p := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t (show f + 1 ≤ e from hgt)) hc.le
  have z := p.trans b
  rw [pow_succ,mul_comm (((n:ℝ)+1)^f),← mul_assoc] at z
  have small := le_of_mul_le_mul_right z (by positivity)
  have large := (div_lt_iff₀ hc).mp hn
  nlinarith

theorem uniform_degree_unique (u : Uniform X aux e) (v : Uniform X aux f) : e = f :=
  le_antisymm (uniform_degree_le u v) (uniform_degree_le v u)

theorem equivalent_exponent (hx : ∀ i, IsFaithfulState (X i)) (hz : ∀ i, IsFaithfulState (Z i))
    (xz : Exact X Z) (zx : Exact Z X) (a b : Fin h) :
    exponent X a = exponent Z b :=
  uniform_degree_unique (faithful_memory hx a false)
    (equivalent_uniform xz zx (faithful_memory hz b false))

end LieMemory
