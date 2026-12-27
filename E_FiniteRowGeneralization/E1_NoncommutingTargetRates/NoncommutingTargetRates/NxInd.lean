import NxIndProj
import NxIndRec

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing
open SupportCompletion CentralTargetRates SymmetricCondition Filter
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {m n s g l : ℕ} {D T U Q : Type}
    [Fintype D] [DecidableEq D] [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    {P V Y : T → Sq D} {W : T → Sq (U ⊕ Q)} {u : U} {ρ r : ℝ}

variable [Fintype T] [DecidableEq T] [Nonempty T]

theorem ind_supplied [Nonempty D] (step : Step) (hy : ∀ i, IsQuantumState (Y i)) :
    Supplied (ScheduleProj Y) Y := by
  apply supplied_of_shared (ind_proj_star Y) (ind_proj_square Y) hy (fun i => range_fix (Y i))
  intro S _ _ _ f _ x hx h
  exact ind_shared step (fun i => ind_proj_star Y (f i)) (fun i => ind_proj_square Y (f i))
    ⟨x,hx,h⟩

variable [Preorder T]

omit [Nonempty T] in
theorem ind_at_target (step : Step) (hy : ∀ i, IsQuantumState (Y i))
    (ho : ∀ i j, i ≤ j ↔
      LinearMap.range (Y i).mulVecLin ≤ LinearMap.range (Y j).mulVecLin) (i : T) (ρ : ℝ) (hr : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, ∀ l : ℕ,
      (l:ℝ) ≤ δ*m → IndEncoder (ScheduleProj Y) i m l ⌊ρ*m⌋₊ := by
  classical
  let : Nonempty (IndUp i) := ⟨⟨i,le_rfl⟩⟩
  obtain ⟨U,Q,_,_,_,_,f,he,hw,hi⟩ := ind_target_frame hy ho i
  obtain ⟨δ,hd,ht⟩ := ind_rotate step f.u hw hi ρ hr
  refine ⟨δ,hd,?_⟩
  filter_upwards [ht] with m hm
  exact fun l hl => ind_up_encoder i f he (hm l hl)

theorem ind_encode (step : Step) (hy : ∀ i, IsQuantumState (Y i))
    (ho : ∀ i j, i ≤ j ↔
      LinearMap.range (Y i).mulVecLin ≤ LinearMap.range (Y j).mulVecLin) :
    CanEncode (ScheduleProj Y) :=
  ind_encode_uniform (ind_at_target step hy ho)

end NoncommutingTargetRates
