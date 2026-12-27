import PulseJoint
import PulseSelection
import PulseBranch

noncomputable section
namespace LieMemory
open Matrix MeasureTheory BlockDiagMemory QuantumCommon Filter
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {h d e n m : ℕ} {X : Fin h → Space d} {a : Fin h}
    {ρ : Space d} {S : Coordinates (2*e) → ℂ → Space d}

set_option maxHeartbeats 2200000 in
theorem pulse_supply (hf : ∀ i, IsFaithfulState (X i)) (hρ : IsFaithfulState ρ)
    (hS : TracePulseSystem X a e S) (μ : Measure (Coordinates (2*e))) (n m : ℕ) :
    TraceStripSupply X ρ e S μ n m := by
  obtain ⟨P,j,y,D,L,v,hs,cv,_,out,dj,⟨t,ht,hv⟩,rfl⟩ := hS
  intro b _ A ha ω hω Φ _ le
  obtain ⟨Q,cu,hr⟩ := pulse_joint P j D out dj ht cv hv hs (fun i => (hf i).1) ha Φ le
  let B := fun x => L (1,v x)
  let F := anchorField (anchor (X a)) B
  let U := anchorField (anchor (A a)) Q
  have cs : Continuous (boundaryMotion F).uncurry := pulse_joint_continuous P j D cv hs
  have us : ∀ x (s : ℝ), F x (Complex.I*s) ∈ unitaryGroup (Fin d) ℂ :=
    anchor_unitary (cfc_predicate Real.log _) B
  have uu : ∀ x (s : ℝ), U x (Complex.I*s) ∈ unitaryGroup (Fin b) ℂ :=
    anchor_unitary (cfc_predicate Real.log _) Q
  refine ⟨{
    F := axisMotion Φ hρ hω cs cu us uu
    W := axisInput n F U ρ ω
    source := rfl
    factor := Eventually.of_forall (axisInput_trace n hρ hω us uu)
    cont := Eventually.of_forall (axis_boundary_continuous Φ hρ hω cs cu us uu)
    U := U
    auxiliary := anchor_normalized _ Q
    contract := ?_
    compare := ?_
    V := (boundaryMotion U).uncurry
    Y := fun z => phaseField (jointState m ρ ω) (-(Complex.I*z.1))
    unit := axis_unit uu
    fix := fun z => axis_fix m hρ hω z.1
    product := fun _ => rfl
  }⟩
  · exact fun T hT => Eventually.of_forall fun x => pulse_contract Φ B Q hρ hω x (hr x) T hT
  · exact Eventually.of_forall fun x => pulse_compare Φ B Q hρ hω x (hr x)

theorem faithful_memory (hf : ∀ i, IsFaithfulState (X i)) (a : Fin h) (aux : Bool) :
    Uniform X aux (exponent X a) := by
  obtain ⟨S,L,δ,hs,_,hρ,_,_,done⟩ := mass_faithful_strip hf a
  exact done aux fun _ n m _ _ _ => pulse_supply hf hρ hs _ n m

theorem memory_estimate (hf : ∀ i, IsFaithfulState (X i)) (a : Fin h) (aux : Bool) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n m : ℕ, m ≤ n →
      c * (max 1 ((m:ℝ) / (((n-m:ℕ):ℝ)+1)^3))^(exponent X a) ≤ (cost aux X n m : ℝ) ∧
      (cost aux X n m : ℝ) ≤ C * ((m:ℝ)+1)^(exponent X a) := faithful_memory hf a aux

theorem memory_lower (hf : ∀ i, IsFaithfulState (X i)) (a : Fin h) :
    ∃ c : ℝ, 0 < c ∧ ∀ n m k : ℕ, m ≤ n → Feasible true X n m k →
      c * (max 1 ((m:ℝ) / (((n-m:ℕ):ℝ)+1)^3))^(exponent X a) ≤ k := by
  obtain ⟨c,_,hc,_,h⟩ := faithful_memory hf a true
  exact ⟨c,hc,fun n m k le f => (h n m le).1.trans (Nat.cast_le.mpr (cost_le f))⟩

theorem memory_window {f p q : ℕ} {Y : Fin h → Space f}
    (hf : ∀ i, IsFaithfulState (X i)) (a : Fin h) (aux : Bool)
    (hy : ∀ i, IsFaithfulState (Y i)) (hp : 0 < p)
    (G : Exact (copies Y p) (copies X q)) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n m k : ℕ, q*m ≤ p*n → p*n ≤ q*m+D →
      Cross aux X Y n m k → c * ((n:ℝ)+1)^(exponent X a) ≤ k :=
  window_lower (faithful_memory hf a aux) hy hp G D

end LieMemory
