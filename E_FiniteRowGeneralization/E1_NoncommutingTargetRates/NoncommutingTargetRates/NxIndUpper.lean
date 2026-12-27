import NxIndAction
import NxRotFrame
import NxScheduleBase

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing
open SupportCompletion CentralTargetRates SymmetricCondition Filter
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {m n s g l : ℕ} {D T U Q : Type}
    [Fintype D] [DecidableEq D] [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    {P V Y : T → Sq D} {W : T → Sq (U ⊕ Q)} {u : U} {ρ r : ℝ}

variable [Preorder T]

abbrev IndUp (i : T) := {j : T // i ≤ j}

omit [DecidableEq D] in
theorem ind_up_pair (ha : ∀ i, (V i)ᴴ = V i) (hp : ∀ i, V i * V i = V i)
    (hh : ∀ i j, i ≤ j → V j * V i = V i) (i : T) :
    HighPair (V i) (fun j : IndUp i => V j.val) :=
  ⟨ha i,hp i,fun j => ha j.val,fun j => hp j.val,fun j => hh i j.val j.property⟩

theorem ind_up_frame (ha : ∀ i, (V i)ᴴ = V i) (hp : ∀ i, V i * V i = V i)
    (hh : ∀ i j, i ≤ j → V j * V i = V i) (i : T) (hn : V i ≠ 0) :
    ∃ (U Q : Type) (_ : Fintype U) (_ : Fintype Q) (_ : DecidableEq U) (_ : DecidableEq Q)
      (f : PathFrame D U Q), f.vᴴ * V i * f.v = FloorP U Q ∧
      let M := fun j : IndUp i => f.vᴴ * V j.val * f.v
      HighPair (FloorP U Q) M ∧ ∀ x, (∀ j, M j *ᵥ x = x) → FloorP U Q *ᵥ x = x := by
  obtain ⟨U,Q,_,_,_,_,f,he⟩ := frame_exists (ha i) (hp i) hn
  exact ⟨U,Q,_,_,_,_,f,he,rot_pair f he (ind_up_pair ha hp hh i) (fun _ h => h ⟨i,le_rfl⟩)⟩

def IndEncoder (V : T → Sq D) (i : T) (m l g : ℕ) : Prop :=
  ∃ (U Q : Type) (_ : Fintype U) (_ : Fintype Q) (_ : DecidableEq U) (_ : DecidableEq Q)
    (f : PathFrame D U Q) (Y : CPTPMap (Space m (U ⊕ Q) Unit)
      (Space m (U ⊕ Q) (Register m l Q))), encoderFor V i g f Y

theorem ind_up_encoder (i : T) (f : PathFrame D U Q) (he : f.vᴴ * V i * f.v = FloorP U Q)
    (h : RotAt f.u (fun j : IndUp i => f.vᴴ * V j.val * f.v) m l g) :
    IndEncoder V i m l g := by
  obtain ⟨F,hg,hc,hf⟩ := ind_fills h
  exact ⟨U,Q,_,_,_,_,f,F,he,hg,hc,fun j hj => hf ⟨j,hj⟩⟩

theorem ind_encode_uniform [Fintype T] [Nonempty T]
    (h : ∀ i, ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop,
      ∀ l : ℕ, (l:ℝ) ≤ δ*m → IndEncoder V i m l ⌊ρ*m⌋₊) :
    CanEncode V := by
  intro ρ hr
  obtain ⟨δ,hd,hw⟩ := ind_uniform (fun i m l => IndEncoder V i m l ⌊ρ*m⌋₊)
    (fun i => h i ρ hr)
  refine ⟨δ,hd,?_⟩
  filter_upwards [hw] with m hm
  exact fun l hl => ⟨_,Nat.floor_le (by positivity),hm l hl⟩

end NoncommutingTargetRates
