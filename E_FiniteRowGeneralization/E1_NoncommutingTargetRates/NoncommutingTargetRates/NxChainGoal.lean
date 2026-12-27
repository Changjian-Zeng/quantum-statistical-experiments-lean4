import NxChainDefs
import NxLower

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert CentralTargetRates SupportCompletion
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {m l g h : ℕ} {T D U Q : Type} [Fintype D] [DecidableEq D]
    [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    [Preorder T] [Fintype T] [DecidableEq T]
    {P : T → Sq D} {γ : T → ℝ} {a ε s : ℝ} {b : T} {p : T → (Unit ⊕ T) → ℝ}

local notation "R" => Register m l Q
local notation "V" => Space m (U ⊕ Q) Unit
local notation "E" => Space m D Unit
local notation "H" => Space m (U ⊕ Q) R
local notation "S" => Super m D Unit Unit
local notation "L" => Fin m → U ⊕ Q
local notation "W" => CPTPMap V H

variable {r : T} {Ω : T → Sq (Fin m → D)}
open scoped Matrix.Norms.Operator


theorem chain_goal (he : ∀ j k, j ≤ k → k ≤ j → P j = P k)
    (ho : ∀ i, IsQuantumState (Ω i))
    (hx : ∀ i, LinearMap.range (Ω i).mulVecLin ≤ rareSpace (P i) m l)
    (f : PathFrame D U Q) (Y : W) (hy : encoderFor P r g f Y)
    (hinv : IsUnit (GroupRep p r).det)
    (A : GroupRows r → GroupRest r → S) (F : GroupRows r → GroupRest r → CPTPMap L V)
    (hf : ∀ i j, sparseSafe l (F i j)) (ha : ∀ i j, PathAligned f (A i j) (F i j))
    (i : GroupRows r) :
    let M := fun v j => DecodeGrid l f.u (F v j)
    let C := fun j => FloorMix Q f.u (γ r) ((GroupRep p r)⁻¹ j) (GroupWeight p r) M
    ChainGoal P γ Ω i.val ((∑ j, (GroupRep p r i j : ℂ) • PathUp f Y (C j)) +
      ∑ k, (GroupWeight p r i k : ℂ) • A i k) := by
  intro M C
  have heq := he i.val r i.property.1 i.property.2
  have hr := frame_pull_rare f _ (hx i.val)
  rw [heq,hy.1] at hr
  refine ⟨r,U,Q,inferInstance,inferInstance,inferInstance,inferInstance,f,by rw [heq,hy.1],?_⟩
  have hadd (B D' : S) (X : Sq E) :
      ActionMap (B+D') X = ActionMap B X + ActionMap D' X := by
    ext u v
    rw [action_apply,Matrix.add_apply,action_apply,action_apply]
    simp only [Matrix.add_apply,add_mul,sum_add_distrib]
  rw [hadd,action_sum_super,action_sum_super]
  simp only [action_smul_super]
  exact global_balance f (γ r) Y hy.2.2.1 hinv (GroupWeight p r) A F hf ha i (ho i.val) hr

end NoncommutingTargetRates
