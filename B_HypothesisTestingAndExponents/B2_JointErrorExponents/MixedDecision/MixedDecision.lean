import CombinedControl
import ResidualWriteback
import MergedAdditivity
import MixedPrecision
import MixedSimulation

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real Filter
open scoped MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [LinearOrder I] {d n : ℕ} {X : I → Mat (Fin d)}
    {C g ε K : ℝ}

set_option maxHeartbeats 1600000 in
theorem mixed_bound [Nonempty I] (hf : ∀ i, IsFaithfulState (X i))
    (hd : Function.Injective X) (hb : pairBound hf C) (he : 0 < ε)
    (F : WordFold d n) (mo : HasMoment F) (cov : CoversIntersections F)
    (joint : JointRetained hf F C g ε) (eff : FoldedReplacement hf F C K g ε) :
    MixedBound X C g ε K n := by
  refine ⟨F,mo,fun w hw => ?_⟩
  let hy := folded_states F (fun i => (hf i).isQuantumState)
  obtain ⟨⟨D⟩,rep⟩ := eff w hw ε he.le le_rfl
  obtain ⟨P,sp,ctl⟩ := rep D
  obtain ⟨k,⟨W⟩⟩ := residual_writeback hy hw (exp_pos _) (exp_pos _).le D sp ctl
  refine ⟨joinedDeviation W.V W.U,gramSum (W.Vᴴ * W.V) W.v,Real.sqrt_nonneg _,
    writeback_deviation hf cov joint hw he.le D sp W,
    writeback_harmonic hf hd hb mo hw W (rest_size k),?_⟩
  intro lt
  have app : RowApproximation (foldedRows F X) w
      (combinedRows W.V W.g W.v W.U W.e W.a W.b)
      ((Fintype.card I:ℝ)*F.size*exp (-(C+ε)*n)+exp (-(C+g/16)*n)) := W.effect
  exact merged_additivity hy hw.1 W.rows W.pos W.unit W.left W.right (exp_pos _).le W.cap lt app

theorem mixed_absolute [Nontrivial I] (hf : ∀ i, IsFaithfulState (X i))
    (hd : Function.Injective X) :
    ∃ C > 0, leastQuantum hf C ∧ ∃ r > 0, ∀ᶠ n : ℕ in atTop,
      additive (copies X n) (exp (-(C+r)*n)) := by
  obtain ⟨C,hc,h,K,_,_,g,hg,_,_,_,ε,he,_,small,q⟩ := folded_replacement hf hd
  refine ⟨C,hc,h,mixed_precision hg he small ?_⟩
  filter_upwards [q] with n u
  obtain ⟨F,mo,_,cov,joint,eff⟩ := u
  exact mixed_bound hf hd h.1 he F mo cov joint eff

theorem mixed_decision (hf : ∀ i, IsFaithfulState (X i)) (hd : Function.Injective X)
    (hc : 2 ≤ Fintype.card I) :
    ∃ C > 0, leastQuantum hf C ∧ ∃ r > 0,
      (∀ᶠ n : ℕ in atTop, ∀ w : I → ℝ, prior w →
        |optimum (weighted w) (error (copies X n)) - pairSum (copies X n) w| ≤
          exp (-(C+r)*n)) ∧
      (∀ᶠ n : ℕ in atTop, SimulationBounds (fun i => (hf i).isQuantumState) n (exp (-(C+r)*n))) ∧
      (∀ w : ℕ → I → ℝ, slow w → ∀ᶠ n : ℕ in atTop,
        |optimum (weighted (w n)) (error (copies X n)) - pairSum (copies X n) (w n)| ≤
          exp (-(r/4)*n) * pairSum (copies X n) (w n)) ∧
      (∀ w : I → ℝ, (∀ i, 0 < w i) → ∀ᶠ n : ℕ in atTop,
        |optimum (weighted w) (error (copies X n)) - pairSum (copies X n) w| ≤
          exp (-(r/4)*n) * pairSum (copies X n) w) := by
  let _ : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp hc
  obtain ⟨C,hc',h,r,hr,hu⟩ := mixed_absolute hf hd
  exact ⟨C,hc',h,r,hr,hu,mixed_simulation hf hd h hr hu,
    mixed_relative hf hd h hr hu,mixed_fixed hf hd h hr hu⟩

end MultipleDecisions