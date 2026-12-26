import SpectralReturn.Expansion
import SpectralReturn.Harmonic
import SpectralReturn.Window
import SpectralReturn.Fidelity

noncomputable section
namespace SpectralReturn
open Real Matrix LatticeReturn QuantumCommon FlagCriteria.Radius BlockDiagMemory
open AuxiliaryRadius Filter Topology
open scoped Kronecker MatrixOrder ComplexOrder
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

def Model (X : Fin 2 → Matrix I I ℂ) (E : Step) (q J : ℝ) :=
  ∃ a b : Spec I, a.op = X 0 ∧ b.op = X 1 ∧ Chart a b E q J

variable {X : Fin 2 → Matrix I I ℂ} {Y : Fin 2 → Matrix O O ℂ} {C D : Step} {q J : ℝ}

theorem channel (x : Model X C q J) (y : Model Y D q J)
    {r n d : ℕ} (hn : d ≤ n) {K : Register r} (hf : fixedBlocks X Y K n (n-d))
    (u v : Spec (Fin r)) (hu : u.op = K 0) (hv : v.op = K 1) (s : ℝ) :
    eval u v (fun t => gap C D q J d n (t-s)) ≤ 0 := by
  obtain ⟨a,b,ha,hb,hc⟩ := x
  obtain ⟨c,e,h₀,h₁,hd⟩ := y
  obtain ⟨Φ,hΦ⟩ := hf
  apply gap_of_harm hc hd hn u v s
  apply harmonic_mono _ _ _ _ Φ _ _ (exp_pos _)
  · rw [Spec.join_op,Spec.join_op,Spec.power_op,Spec.power_op,ha,h₀,hu]
    exact hΦ 0
  rw [Spec.join_op,Spec.join_op,Spec.power_op,Spec.power_op,hb,h₁,hv]
  exact hΦ 1

theorem exp_estimates {r : ℕ} {K : Register r} (hk : PairwiseAux K)
    (u v : Spec (Fin r)) (hu : u.op = K 0) (hv : v.op = K 1) {p t : ℝ} (hp : 0 < p)
    (small : p * mass u v ≤ 2 * exp (-(t/2))) :
    (CFC.sqrt (K 0) * CFC.sqrt (K 1)).trace.re ≤ 2/p * exp (-(t/2)) ∧
    rootFidelity (K 0) (K 1) ≤ √(2/p) * exp (-(t/4)) ∧
    (Commute (K 0) (K 1) → rootFidelity (K 0) (K 1) ≤ 2/p * exp (-(t/2))) := by
  have f : mass u v ≤ 2/p * exp (-(t/2)) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm]
    exact small
  have w := root_le u v (hu.symm ▸ hk.2.1 0) (hv.symm ▸ hk.2.1 1)
  rw [hu,hv] at w
  rw [← hu,← hv,← affinity]
  refine ⟨f,?_,fun hc => (root_eq_of_commute u v hc).trans_le f⟩
  rw [hu,hv]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),sq (exp _),← exp_add,show -(t/4)+ -(t/4) = -(t/2) by ring]
  exact w.trans f

end SpectralReturn
