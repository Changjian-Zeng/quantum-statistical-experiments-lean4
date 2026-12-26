import JointPulseData
import JointDeficit

noncomputable section
namespace LieMemory
open Matrix MeasureTheory Filter BlockDiagMemory QuantumCommon
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker Topology

variable {d f b h m n k : ℕ} {X : Fin h → Space d} {Y : Fin h → Space f} {A : Fin h → Space b}
  {aux : Bool} {a : Fin h} {P : LineData d} {Q : LineData f}

theorem joint_rim (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef) (ha : ∀ i, (A i).PosDef)
    (Φ : CPTPMap (Word d n × Fin b) (Word f m × Fin b))
    (hΦ : ∀ i, Φ.apply (copies X n i ⊗ₖ A i) ≤ copies Y m i ⊗ₖ A i)
    (hp : PairedPulse X Y a P Q) :
    ∃ U : LineData b, ∀ t : ℝ,
      Φ.apply (jointState n (rimState (X a) P t) (rimState (A a) U t)) ≤
        jointState m (rimState (Y a) Q t) (rimState (A a) U t) := by
  obtain ⟨U,sel⟩ := hp.lift A
  refine ⟨U,fun u => ?_⟩
  obtain ⟨i,s,hs,ex,ey,ea⟩ := sel u
  rw [rimState_row (X := X) (a := a) (S := P) i s u ex,
      rimState_row (X := Y) (a := a) (S := Q) i s u ey,
      rimState_row (X := A) (a := a) (S := U) i s u ea]
  have hd : (direction (X a) (X i)).IsHermitian := cfc_predicate Real.log _
  have hf : (direction (Y a) (Y i)).IsHermitian := cfc_predicate Real.log _
  have ht : (direction (A a) (A i)).IsHermitian := cfc_predicate Real.log _
  rw [← pulseJoint_gram, ← pulseJoint_gram]
  refine kraus_row Φ (pulseGenerator_adjoint hd ht n) (pulseGenerator_adjoint hf ht m)
    (pulseJoint_unit _ _ _) ?_ ?_ hs
  · rw [pulseJoint_base (hx a) (ha a),pulseJoint_base (hy a) (ha a)]
    exact hΦ a
  · rw [pulseJoint_end (hx a) (hx i) (ha a) (ha i),pulseJoint_end (hy a) (hy i) (ha a) (ha i)]
    exact hΦ i

theorem cross_log (hx : ∀ i, IsFaithfulState (X i)) (hy : ∀ i, IsFaithfulState (Y i))
    (input : Cross aux X Y n m k) (hp : PairedPulse X Y a P Q) :
    (m:ℝ) * logOffset (lineShift (Y a) Q) ≤ (n:ℝ) * logOffset (lineShift (X a) P) := by
  have hd : d ≠ 0 := by
    intro h
    subst d
    have h' := (hx a).2
    simp [Matrix.trace] at h'
  have hf : f ≠ 0 := by
    intro h
    subst f
    have h' := (hy a).2
    simp [Matrix.trace] at h'
  let _ : NeZero d := ⟨hd⟩
  let _ : NeZero f := ⟨hf⟩
  have hρ := gibbs_faithful (lineShift_hermitian (X a) P)
  obtain ⟨b,_,A,ha,ω,hω,Φ,_,fixed,le⟩ :=
    cross_stationary hx hy input (tensorPowerMat_isFaithfulState hρ n)
  obtain ⟨U,hr⟩ := joint_rim (fun i => (hx i).1) (fun i => (hy i).1) ha Φ le hp
  exact joint_offset Φ (X a) (Y a) (A a) P Q U hω fixed hr

theorem cross_plain (input : Exact (copies X n) (copies Y m)) :
    ∃ k, Cross false X Y n m k := by
  obtain ⟨Φ,hΦ⟩ := input
  exact ⟨Fintype.card (Word f m)+1,Nat.succ_pos _,Or.inl
    ⟨Φ,fun j => (Matrix.rank_le_card_height _).trans (Nat.le_succ _),hΦ⟩⟩

theorem cross_return (ha : Admissible A)
    (input : Exact (fun i => copies X n i ⊗ₖ A i) (fun i => copies Y m i ⊗ₖ A i)) :
    ∃ k, Cross true X Y n m k := by
  obtain ⟨Φ,hΦ⟩ := input
  exact ⟨Fintype.card (Word f m × Fin b)+1,Nat.succ_pos _,Or.inr
    ⟨rfl,b,A,ha,Φ,fun j => (Matrix.rank_le_card_height _).trans (Nat.le_succ _),hΦ⟩⟩

theorem cross_log_limit (hx : ∀ i, IsFaithfulState (X i)) (hy : ∀ i, IsFaithfulState (Y i))
    {N M : ℕ → ℕ} {r : ℝ} (hn : Tendsto N atTop atTop)
    (lim : Tendsto (fun j => (M j : ℝ) / (N j : ℝ)) atTop (𝓝 r))
    (input : ∀ j, ∃ k, Cross aux X Y (N j) (M j) k) (hp : PairedPulse X Y a P Q) :
    r * logOffset (lineShift (Y a) Q) ≤ logOffset (lineShift (X a) P) := by
  apply le_of_tendsto (lim.mul_const _)
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
  obtain ⟨k,hk⟩ := input j
  have pos : 0 < (N j : ℝ) := by exact_mod_cast hj
  rw [div_mul_eq_mul_div,div_le_iff₀ pos,mul_comm _ (N j : ℝ)]
  exact cross_log hx hy hk hp

theorem cross_log_equal (hx : ∀ i, IsFaithfulState (X i)) (hy : ∀ i, IsFaithfulState (Y i))
    {N M L H : ℕ → ℕ} {r : ℝ} {rev : Bool} (hr : 0 < r)
    (hn : Tendsto N atTop atTop)
    (lim : Tendsto (fun j => (M j : ℝ) / (N j : ℝ)) atTop (𝓝 r))
    (input : ∀ j, ∃ k, Cross aux X Y (N j) (M j) k)
    (hl : Tendsto L atTop atTop)
    (lim' : Tendsto (fun j => (H j : ℝ) / (L j : ℝ)) atTop (𝓝 r⁻¹))
    (output : ∀ j, ∃ k, Cross rev Y X (L j) (H j) k) (hp : PairedPulse X Y a P Q) :
    logOffset (lineShift (X a) P) = r * logOffset (lineShift (Y a) Q) := by
  exact le_antisymm ((inv_mul_le_iff₀ hr).mp (cross_log_limit hy hx hl lim' output hp.symm))
    (cross_log_limit hx hy hn lim input hp)

end LieMemory
