import NxChainRow
import NxChainGoal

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


theorem chain_build [Nonempty D] (v : PathReady T D m l g h a ε γ b s)
    (hp : ∀ i j, 0 ≤ p i j) (hs : ∀ i, ∑ j, p i j = 1)
    (ht : ∀ i j, Rep p i j ≠ 0 → j ≤ i) (hd : ‖Rep p - 1‖ ≤ Real.exp (-a*m))
    (he : ∀ j k, j ≤ k → k ≤ j → P j = P k)
    (hh : ∀ j k, j ≤ k → P k * P j = P j)
    (ho : ∀ i, IsQuantumState (Ω i))
    (hx : ∀ i, LinearMap.range (Ω i).mulVecLin ≤ rareSpace (P i) m l)
    (B : T → CPTPMap E E) (hb : ∀ i, KrausDegree g (B i).toCPMap)
    (hz : ∀ i, goodAt l (P i) (SuperMat m D Unit Unit (B i).toLinearMap))
    (hw : ∀ r, ∃ (U Q : Type) (_ : Fintype U) (_ : Fintype Q)
      (_ : DecidableEq U) (_ : DecidableEq Q)
      (f : PathFrame D U Q) (Y : CPTPMap (Space m (U ⊕ Q) Unit)
        (Space m (U ⊕ Q) (Register m l Q))), encoderFor P r g f Y) :
    ∃ A : T → S, (∀ i, ChainRow P γ l i (A i)) ∧
      ∀ i, ChainGoal P γ Ω i ((∑ j, (Rep p i j : ℂ) • A j) +
        (Fail p i : ℂ) • SuperMat m D Unit Unit (B i).toLinearMap) := by
  let B' := fun i => SuperMat m D Unit Unit (B i).toLinearMap
  have hc (i : T) : QCert.channel (ActionMap (B' i)) := by
    unfold B'
    rw [action_recover]
    exact kraus_channel _
  refine group_solve_path (γ := γ) (l := l) (g := g) ht B' (ChainRow P γ l) (ChainGoal P γ Ω) ?_
  intro r low hl hpath
  obtain ⟨U,Q,_,_,_,_,f,Y,hy⟩ := hw r
  choose F hF hsafe using frame_feed f hy.1 B' hc hz low hl he
  let M := fun i j => DecodeGrid l f.u (F i j)
  let C := fun j => FloorMix Q f.u (γ r) ((GroupRep p r)⁻¹ j) (GroupWeight p r) M
  refine ⟨fun i => PathUp f Y (C i),?_,?_,?_⟩
  · intro i
    obtain ⟨h₁,h₂,h₃⟩ := v.group_layer hp hs ht hd r f B' low (group_plain B hb)
      hpath F (fun i j _ => hF i j) hsafe i
    exact chain_row (i := i) he hh f Y hy (v.choice.pos r).le
      (by linarith [v.choice.half r]) (C i) h₁ h₂ h₃
  · exact v.group_branch hp hs ht hd r f B' low (group_plain B hb)
      hpath F (fun i j _ => hF i j) Y hy.2.1
  have hi := (rep_small (v.choice.half r).le (v.choice.adj r).le v.large).1
  have hu := (group_inverse hd (by linarith) r).1
  exact chain_goal he ho hx f Y hy hu (GroupTail r B' low) F hsafe hF

end NoncommutingTargetRates
