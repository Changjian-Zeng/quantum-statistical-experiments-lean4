import QuantumCommon.IndexOrderBitFlip
import QuantumCommon.IndexOrderCoverRate
import QuantumCommon.Parallel

/-! Deleting any one row makes the two parity experiments equivalent
by a single coordinate flip. Every finite cover by proper subsets
therefore admits a unit-rate exchange. -/

namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 700000

variable {σ E : Type}

def indexBitDelete (k : Option σ) : Set (Option σ) := {i | i ≠ k}

variable [Fintype σ] [DecidableEq σ]

private def indexBitOmit : Option σ → Equiv.Perm (σ → Bool)
  | none => Equiv.refl _
  | some k => indexBitFlip k

omit [Fintype σ] in
private theorem indexBitOmit_inv (k : Option σ) : Function.Involutive (indexBitOmit k) := by
  cases k with
  | none => exact fun _ => rfl
  | some k => exact indexBitFlip_inv k

theorem indexBit_omit_law (t : ℝ) (k i : Option σ) (h : i ≠ k) (x : σ → Bool) :
    indexBitP t i (indexBitOmit k x) = indexBitQ t i x := by
  cases k with
  | none =>
    cases i with
    | none => exact (h rfl).elim
    | some _ => rfl
  | some k =>
    cases i with
    | none => simp only [indexBitOmit,indexBitP,indexBitQ,indexBitFlip_check]
    | some i =>
      have hi : i ≠ k := fun he => h (congrArg some he)
      simp only [indexBitOmit,indexBitP,indexBitQ,indexBitFlip_other hi]

/-- The direction is independent of the hypothesis and the same channel
implements both conversions on the retained rows. -/
theorem indexBit_face (t : ℝ) (k : Option σ) :
    ∃ T : CPTPMap (σ → Bool) (σ → Bool), ∀ i, i ≠ k →
      T.apply (indexBitX t i) = indexBitY t i ∧ T.apply (indexBitY t i) = indexBitX t i := by
  let e := indexBitOmit k
  let T := relabel (Equiv.refl _) e (CPTPMap.id (σ → Bool))
  have he (A : Matrix (σ → Bool) (σ → Bool) ℂ) : T.apply A = A.submatrix e e := by
    simpa [T] using relabel_apply (Equiv.refl _) e (CPTPMap.id _) A
  refine ⟨T,fun i hi => ?_⟩
  have h : (indexBitX t i).submatrix e e = indexBitY t i := by
    rw [indexBitX,indexBitY,diagLaw,diagLaw,submatrix_diagonal_equiv]
    apply congrArg diagonal
    funext x
    exact congrArg Complex.ofReal (indexBit_omit_law t k i hi x)
  refine ⟨(he _).trans h,?_⟩
  rw [he,← h]
  ext x y
  simp only [submatrix_apply,e]
  rw [indexBitOmit_inv k x,indexBitOmit_inv k y]

theorem indexBit_proper (t : ℝ) (S : Set (Option σ)) (hs : S ≠ Set.univ) :
    Exact (fun i : S => indexBitX t i.val) (fun i : S => indexBitY t i.val) ∧
    Exact (fun i : S => indexBitY t i.val) (fun i : S => indexBitX t i.val) := by
  obtain ⟨k,hk⟩ : ∃ k, k ∉ S := by
    by_contra! h
    exact hs (Set.eq_univ_of_forall h)
  obtain ⟨T,hT⟩ := indexBit_face t k
  have hn (i : S) : i.val ≠ k := fun h => hk (h ▸ i.property)
  exact ⟨⟨T,fun i => (hT _ (hn i)).1⟩,⟨T,fun i => (hT _ (hn i)).2⟩⟩

theorem indexBit_across_of_proper [Fintype E] {R : E → Set (Option σ)}
    (hc : ∀ i, ∃ e, i ∈ R e) (hp : ∀ e, R e ≠ Set.univ) (t : ℝ) (n : ℕ) :
    indexAcross R (indexBitX t) (indexBitY t) n n ∧
      indexAcross R (indexBitY t) (indexBitX t) n n :=
  ⟨indexAcross_assemble hc fun e => Or.inl (exact_power (indexBit_proper t _ (hp e)).1 n),
   indexAcross_assemble hc fun e => Or.inl (exact_power (indexBit_proper t _ (hp e)).2 n)⟩

variable [Nonempty σ]

omit [Fintype σ] [DecidableEq σ] in
theorem indexBit_cover (i : Option σ) : ∃ k, i ∈ indexBitDelete k := by
  cases i with
  | none =>
    obtain ⟨j⟩ := ‹Nonempty σ›
    exact ⟨some j,by simp [indexBitDelete]⟩
  | some j => exact ⟨none,by simp [indexBitDelete]⟩

theorem indexBit_across (t : ℝ) (n : ℕ) :
    indexAcross indexBitDelete (indexBitX (σ := σ) t) (indexBitY t) n n ∧
      indexAcross indexBitDelete (indexBitY (σ := σ) t) (indexBitX t) n n :=
  indexBit_across_of_proper indexBit_cover
    (fun k => fun h => (show k ∉ indexBitDelete k by simp [indexBitDelete]) (by rw [h]; trivial)) t n

theorem indexBit_rates (σ : Type) [Fintype σ] [DecidableEq σ] [Nonempty σ] (t : ℝ) :
    (1:ℝ) ∈ eventualRates (indexAcross indexBitDelete (indexBitX (σ := σ) t) (indexBitY t)) ∧
    (1:ℝ) ∈ eventualRates (indexAcross indexBitDelete (indexBitY (σ := σ) t) (indexBitX t)) := by
  refine ⟨⟨zero_le_one,0,fun n _ => ?_⟩,⟨zero_le_one,0,fun n _ => ?_⟩⟩
  · simpa using (indexBit_across (σ := σ) t n).1
  · simpa using (indexBit_across (σ := σ) t n).2

end QuantumCommon
