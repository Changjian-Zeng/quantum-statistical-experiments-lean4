import SingleControl
import TensorControl
import MeshChannel
noncomputable section
namespace WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 3000000

theorem zero_step_failure :
    ¬ Grid15.Window 0 1 (fun _ => 0) (fun _ => 1) (fun j => (j:ℝ)) := by
  intro h
  have e := (h 0 1 le_rfl).1
  norm_num [moment] at e

theorem rational_grid {d : ℕ} (hd : 2 ≤ d) :
    let h := 1/(d:ℝ)
    (nodes h).Finite ∧ ∀ w ∈ nodes h, 0 < w ∧ w < 1 ∧ ∃ u : ℚ, (u:ℝ) = w := by
  have dp : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨finite_nodes (by positivity),?_⟩
  rintro w ⟨k,rfl,b⟩
  refine ⟨by positivity,b,1/(d:ℚ)*(1+1/(d:ℚ))^k,?_⟩
  push_cast
  rfl

variable {I U W : Type} [Fintype I] [DecidableEq I] [Fintype U] [Fintype W]
    {P : U → Sq I} {x : U → ℝ} {L h D : ℝ} {n : ℕ}

theorem tensor_check (p : ∀ i, 0 ≤ P i) (pt : ∑ i, P i = 1)
    (px : ∀ i, x i ∈ Set.Icc 0 L) (lp : 0 ≤ L) (hp : 0 < h) (hs : h*L ≤ 1/5)
    (loss : (n:ℝ)*(5*h*L^2) ≤ D)
    {Q : W → Sq (Fin n → I)} {u : W → ℝ}
    (eq : ∀ s, expo Q u s = tensorPowerMat (expo P x s) n) :
    SourceControl Q u h D := by
  have a := tensor_control p (single_control p pt px hp lp hs) n
  obtain ⟨V,fv,R,z,r,up,b⟩ := source_control_mono a loss
  rw [expo_tensor] at up
  refine ⟨V,fv,R,z,r,(eq h).le.trans up,?_⟩
  intro s sp sl
  have k := b s sp sl
  unfold Both at k ⊢
  rw [expo_tensor,expo_tensor] at k
  rw [eq,eq]
  exact k

theorem endpoint_check (p : ∀ i, 0 ≤ P i) (pt : ∑ i, P i = 1)
    (px : ∀ i, x i ∈ Set.Icc 0 L) (lp : 0 ≤ L) (hp : 0 < h) (hu : h < 1)
    (hs : h*L ≤ 1/5) (loss : 5*h*L^2 ≤ D)
    {Q : W → Sq I} {y : W → ℝ}
    (q : ∀ j, 0 ≤ Q j) (qt : ∑ j, Q j = 1) (yd : ∀ j, h*y j ≤ D)
    (mesh : ∀ w ∈ nodes h, Both P Q x y w) :
    ∀ s : ℝ, 0 < s → s ≤ 1 → Both P Q x (fun j => y j-D) s :=
  fun _ a b => grid_to_powers hp hu p q qt (fun i => (px i).1) yd
    ((by positivity : 0 ≤ 5*h*L^2).trans loss)
    (source_control_mono (single_control p pt px hp lp hs) loss) mesh a b

#check mesh_rate
#check channel_rate
#check physical_rate
#check fixed_rate
#check joint_raw
#check logistic_all
#check columns_all
#check envelope

end WindowBridge
#print axioms WindowBridge.zero_step_failure
#print axioms WindowBridge.rational_grid
#print axioms WindowBridge.tensor_check
#print axioms WindowBridge.endpoint_check
