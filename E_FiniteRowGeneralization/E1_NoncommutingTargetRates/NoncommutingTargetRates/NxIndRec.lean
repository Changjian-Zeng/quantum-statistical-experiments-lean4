import NxIndUpper
import NxRot

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing
open SupportCompletion CentralTargetRates SymmetricCondition Filter
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {m n s g l : ℕ} {D T U Q : Type}
    [Fintype D] [DecidableEq D] [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    {P V Y : T → Sq D} {W : T → Sq (U ⊕ Q)} {u : U} {ρ r : ℝ}

theorem IndRot.plain (f : PathFrame D U Q)
    (h : IndRot f.u (fun i => f.vᴴ * V i * f.v)) : IndPlain V := by
  intro ρ hr
  obtain ⟨δ,hd,hw⟩ := h ρ hr
  refine ⟨δ,hd,?_⟩
  filter_upwards [hw] with m hm
  exact fun l hl => rot_plain f (hm l hl)

theorem ind_recurse (step : Step) (n : ℕ) :
    ∀ (T D : Type) [Fintype T] [DecidableEq T] [Fintype D] [DecidableEq D],
      Fintype.card T = n → ∀ V : T → Sq D, (∀ i, (V i)ᴴ = V i) → (∀ i, V i * V i = V i) →
      (∃ x, x ≠ 0 ∧ ∀ i, V i *ᵥ x = x) → IndPlain V := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T D _ _ _ _ hT V ha hp hx
    rcases isEmpty_or_nonempty T with h | h
    · exact ind_empty V
    obtain ⟨U,Q,_,_,_,_,f,hw,hi⟩ := rot_frame ha hp hx
    apply IndRot.plain f
    apply ind_rot step f.u hw hi
    intro a
    obtain ⟨x,hx,hf⟩ := ind_common f.u hw
    exact ih _ ((zero_drop_size a).trans_eq hT) (DropRow a) (U ⊕ Q) rfl _
      (fun i => hw.rows i.val) (fun i => hw.square i.val) ⟨x,hx,fun i => hf i.val⟩

variable [Fintype T] [DecidableEq T]

theorem ind_plain (step : Step) (ha : ∀ i, (V i)ᴴ = V i) (hp : ∀ i, V i * V i = V i)
    (hx : ∃ x, x ≠ 0 ∧ ∀ i, V i *ᵥ x = x) :
    IndPlain V :=
  ind_recurse step _ T D rfl V ha hp hx

theorem ind_shared (step : Step) (ha : ∀ i, (V i)ᴴ = V i) (hp : ∀ i, V i * V i = V i)
    (hx : ∃ x, x ≠ 0 ∧ ∀ i, V i *ᵥ x = x) :
    SharedSmall V :=
  (ind_plain step ha hp hx).shared

theorem ind_rotate [Nonempty T] (step : Step) (u : U) (h : HighPair (FloorP U Q) W)
    (hi : ∀ x, (∀ i, W i *ᵥ x = x) → FloorP U Q *ᵥ x = x) :
    IndRot u W := by
  apply ind_rot step u h hi
  intro a
  obtain ⟨x,hx,hf⟩ := ind_common u h
  exact ind_plain step (fun i => h.rows i.val) (fun i => h.square i.val)
    ⟨x,hx,fun i => hf i.val⟩

end NoncommutingTargetRates
