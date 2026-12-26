import OrbitSimple
import OrbitTensorExponential
import ResolvingChannel

noncomputable section
namespace LieMemory
open Matrix Module BlockDiagMemory NormedSpace
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {h d n m : ℕ} {X : Fin h → Space d}

theorem full_tensor_adjoint (d m : ℕ) :
    AdjointClosed (acts (fun i : Space d => tensorMatrix m i)) := by
  intro i
  refine ⟨iᴴ,fun u v => ?_⟩
  exact (LinearMap.adjoint_inner_left (tensorAction m i) v u).symm.trans
    (by rw [← tensor_adjoint]; rfl)

theorem full_copies_commute (hx : ∀ i, IsFaithfulState (X i)) (M : TensorMat d m)
    (hm : ∀ j : Space d, Commute M (tensorMatrix m j)) (i : Fin h) :
    Commute M (copies X m i) := by
  have he := (hm (CFC.log (X i))).exp_right
  rw [tensor_exp,CFC.exp_log _ (hx i).1.isStrictlyPositive] at he
  exact he

theorem sharp_upper (hx : ∀ i, IsFaithfulState (X i)) (aux : Bool) (le : m ≤ n) :
    cost aux X n m ≤ (m+1)^(d*(d-1)/2) := by
  simpa only [one_pow,one_mul] using
    upper_from_dimension (e := d*(d-1)/2) aux hx le Nat.one_pos
      (full_tensor_adjoint d m) (full_copies_commute hx)
      (fun P q => by
        rw [one_pow,one_mul]
        exact tensor_simple_dimension m P q.1 q.2.1 (simple_restrict q))

open Filter QuantumCommon
open scoped Topology

theorem state_copies_commute (hx : ∀ i, IsQuantumState (X i)) (M : TensorMat d m)
    (hm : ∀ j : Space d, Commute M (tensorMatrix m j)) (i : Fin h) :
    Commute M (copies X m i) := by
  let Q : ℝ → Space d := fun t => X i + t • (1 : Space d)
  let T : ℝ → TensorMat d m := fun t => tensorPowerMat (Q t) m
  have hq : Continuous Q := by unfold Q; fun_prop
  have ht : Continuous T := by
    apply continuous_matrix
    intro x y
    simp only [T,tensorPowerMat_apply]
    exact continuous_finsetProd _ fun k _ => hq.matrix_elem (x k) (y k)
  have lim : Tendsto T (𝓝[>] 0) (𝓝 (copies X m i)) := by
    have hzero : T 0 = copies X m i := by simp [T,Q,copies]
    rw [← hzero]
    exact (ht.tendsto _).mono_left nhdsWithin_le_nhds
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds.mul lim)
    (lim.mul tendsto_const_nhds)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hpos : (Q t).PosDef := by
    have hp : (t • (1 : Space d)).PosDef :=
      Matrix.PosDef.one.smul (show 0 < t from ht)
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ((hx i).1.isHermitian.add hp.isHermitian) ?_
    intro x hne
    rw [Matrix.add_mulVec,dotProduct_add]
    exact add_pos_of_nonneg_of_pos ((hx i).1.dotProduct_mulVec_nonneg x) (hp.dotProduct_mulVec_pos hne)
  have he := (hm (CFC.log (Q t))).exp_right
  rw [tensor_exp,CFC.exp_log _ hpos.isStrictlyPositive] at he
  exact he.eq

private theorem state_drop (hx : ∀ i, IsQuantumState (X i)) (le : m ≤ n) :
    Exact (copies X n) (copies X m) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨Φ,hΦ⟩ := exact_drop (copies X m) (copies X l)
    (fun i => by rw [copies,tensorPowerMat_trace,(hx i).2,one_pow])
  refine ⟨relabel (splitWord (Fin d) m l) (Equiv.refl _) Φ,fun i => ?_⟩
  dsimp only [copies] at hΦ ⊢
  rw [tensor_split,relabel_apply,hΦ i]
  rfl

theorem sharp_delivery (hx : ∀ i, IsQuantumState (X i)) (le : m ≤ n) :
    RankExact ((m+1)^(d*(d-1)/2)) (copies X n) (copies X m) := by
  obtain ⟨B⟩ := resolve_from_dimension (e := d*(d-1)/2) (t := 1)
    (full_tensor_adjoint d m) (state_copies_commute hx)
    (fun P q => by
      rw [one_pow,one_mul]
      exact tensor_simple_dimension m P q.1 q.2.1 (simple_restrict q))
  obtain ⟨Φ,hΦ⟩ := state_drop hx le
  refine ⟨B.channel.comp Φ,fun j => ?_,fun i => ?_⟩
  · have b := B.width (finProdFinEquiv.symm j).1
    rw [one_pow,one_mul] at b
    exact (rank_mul_le_left _ _).trans b
  · rw [CPTPMap.comp_apply,hΦ,B.fixed]

theorem sharp_upper_states (hx : ∀ i, IsQuantumState (X i)) (aux : Bool) (le : m ≤ n) :
    cost aux X n m ≤ (m+1)^(d*(d-1)/2) :=
  cost_le ⟨by positivity, Or.inl (sharp_delivery hx le)⟩

end LieMemory
