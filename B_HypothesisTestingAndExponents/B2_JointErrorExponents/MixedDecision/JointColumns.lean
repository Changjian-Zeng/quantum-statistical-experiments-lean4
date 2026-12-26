import EdgeColumns

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder
variable {d n : ℕ} {A B J : Mat (Fin d)}

variable {I : Type} [Fintype I] [LinearOrder I] {X : I → Mat (Fin d)}
    {i j : I} {F : WordFold d n} {C K η : ℝ} {w : I → ℝ}

theorem joint_columns (hf : ∀ i, IsFaithfulState (X i)) (hl : CommonLevels hf C K)
    (mo : HasMoment F) (cov : CoversIntersections F)
    (hw : prior w) (hη : 0 ≤ η) (ne : i ≠ j) (hc : Commute (X i) (X j)) :
    let t := exp (-(C+η)*(n:ℝ))
    let T := retainedProjector (folded_states F (fun i => (hf i).isQuantumState)) w t
    Nonempty (EdgeColumns (w i • foldedRows F X i) (w j • foldedRows F X j)
      (T i * T j) t (exp (-(C-K*η)*(n:ℝ)))) := by
  intro t T
  let hx := fun i => (hf i).isQuantumState
  let hy := folded_states F hx
  obtain ⟨h,c,p,e,_,_,_,_,a,b⟩ := cov I X hx w t i j hc
  refine edge_with_levels (hy i).1 (hy j).1 p e h a b (w i) (w j) ?_
  intro v hv x y u z f
  have m : T i * T i = T i := retained_idem hy w t i
  have q : T j * T j = T j := retained_idem hy w t j
  have r : T i * T j = T j * T i := c.eq
  have fi : T i *ᵥ v = v := by
    calc
      _ = T i *ᵥ ((T i * T j) *ᵥ v) := by rw [f]
      _ = _ := by rw [mulVec_mulVec,← Matrix.mul_assoc,m,f]
  have fj : T j *ᵥ v = v := by
    calc
      _ = T j *ᵥ ((T i * T j) *ᵥ v) := by rw [f]
      _ = _ := by rw [mulVec_mulVec,r,← Matrix.mul_assoc,q,← r,f]
  have s := hl n F mo w hw η hη i j ne v hv x y u z fi fj
  exact ⟨⟨fixed_retained_level hy i hv u fi,s.1⟩,fixed_retained_level hy j hv z fj,s.2⟩

def jointBlock (X : I → Mat (Fin d)) (T : I → Mat (Fin n)) (i j : I) : Mat (Fin n) := by
  classical
  exact if i ≠ j ∧ Commute (X i) (X j) then T i * T j else 0

abbrev JointTable (X : I → Mat (Fin d)) (A T : I → Mat (Fin n)) (t r : ℝ) :=
  ∀ i j, EdgeColumns (A i) (A j) (jointBlock X T i j) t r

theorem joint_table (hf : ∀ i, IsFaithfulState (X i)) (hl : CommonLevels hf C K)
    (mo : HasMoment F) (cov : CoversIntersections F)
    (hw : prior w) (hη : 0 ≤ η) :
    let t := exp (-(C+η)*(n:ℝ))
    let T := retainedProjector (folded_states F (fun i => (hf i).isQuantumState)) w t
    Nonempty (JointTable X (fun i => w i • foldedRows F X i) T t (exp (-(C-K*η)*(n:ℝ)))) := by
  classical
  intro t T
  refine ⟨fun i j => Classical.choice ?_⟩
  unfold jointBlock
  split
  next h => exact joint_columns hf hl mo cov hw hη h.1 h.2
  exact ⟨EdgeColumns.empty _ _ _ _⟩

end MultipleDecisions
