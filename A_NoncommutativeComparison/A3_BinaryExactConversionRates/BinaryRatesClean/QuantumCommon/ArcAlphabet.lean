import QuantumCommon.ArcTaylorCut
import QuantumCommon.ArcRootWordNecessary

/-! Simultaneous truncation of word length and modular displacements.
The alphabet of rows may itself be infinite. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Module
open scoped ComplexOrder
set_option maxHeartbeats 1400000
variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {u : τ}

def arcBound (I J : Type) [Fintype I] [Fintype J] : ℕ :=
  Fintype.card I ^ 2 + Fintype.card J ^ 2

private def arcWalk : List Bool → ℤ
  | [] => 0
  | a :: l => (if a then 1 else -1) + arcWalk l

private theorem arcWalk_le (l : List Bool) : (arcWalk l).natAbs ≤ l.length := by
  induction l with
  | nil => decide
  | cons a l ih =>
    rw [arcWalk,List.length_cons]
    split <;> omega

private theorem arcWalk_surj (z : ℤ) : ∃ l, arcWalk l = z := by
  induction z using Int.induction_on with
  | zero => exact ⟨[],rfl⟩
  | succ i ih =>
    obtain ⟨l,e⟩ := ih
    exact ⟨true::l,by rw [arcWalk,e]; simp [add_comm]⟩
  | pred i ih =>
    obtain ⟨l,e⟩ := ih
    exact ⟨false::l,by rw [arcWalk,e]; simp; omega⟩

theorem arcAlphabet_extend (hx : (X u).PosDef) (hy : (Y u).PosDef) (i : τ)
    (K : Submodule ℂ (Sq I × Sq J))
    (hk : ∀ z : ℤ, z.natAbs ≤ arcBound I J →
      (arcRootLetter X u (i,z),arcRootLetter Y u (i,z)) ∈ K)
    (z : ℤ) : (arcRootLetter X u (i,z),arcRootLetter Y u (i,z)) ∈ K := by
  let w := fun l => (arcRootLetter X u (i,arcWalk l),arcRootLetter Y u (i,arcWalk l))
  let T : Bool → Sq I × Sq J →ₗ[ℂ] Sq I × Sq J := fun a =>
    { toFun := fun p => (arcRootShift (X u) (if a then 1 else -1) p.1,
        arcRootShift (Y u) (if a then 1 else -1) p.2)
      map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add,arcRootShift,Matrix.mul_add,Matrix.add_mul]; rfl
      map_smul' := by intros; simp only [Prod.smul_fst,Prod.smul_snd,arcRootShift,Matrix.mul_smul,Matrix.smul_mul]; rfl }
  have he (a : Bool) (l : List Bool) : w (a::l) = T a (w l) := by
    let b : ℤ := if a then 1 else -1
    have g {A : Type} [Fintype A] [DecidableEq A] {Z : τ → Sq A} (h : (Z u).PosDef) :
        arcRootLetter Z u (i,b+arcWalk l) = arcRootShift (Z u) b (arcRootLetter Z u (i,arcWalk l)) := by
      simp only [arcRootLetter,arcRootShift,Int.cast_add,
        show ((b:ℝ)+arcWalk l)/2 = b/2 + arcWalk l/2 by ring,
        show -((b:ℝ)+arcWalk l)/2 = -(arcWalk l:ℝ)/2 + -b/2 by ring,mpow_add h,Matrix.mul_assoc]
    exact Prod.ext (g (Z:=X) hx) (g (Z:=Y) hy)
  obtain ⟨l,rfl⟩ := arcWalk_surj z
  apply arcTaylorCut_linear w T he K _ l
  intro m hm
  apply hk
  have hd : finrank ℂ (Sq I × Sq J) = arcBound I J := by
    simp [arcBound,Sq,Module.finrank_matrix,sq]
  exact (arcWalk_le m).trans (hm.trans hd.le)

/-- Restricting shifts loses no information even if one prescribes the
length before choosing the shifts. -/
theorem arcAlphabet_fixed (hx : (X u).PosDef) (hy : (Y u).PosDef)
    (l : List (τ × ℤ)) (A : Sq I) (B : Sq J)
    (he : ∀ w : List (τ × ℤ), w.length = l.length →
      (∀ e ∈ w, e.2.natAbs ≤ arcBound I J) →
      (A * indexWord (arcRootLetter X u) w * X u).trace =
      (B * indexWord (arcRootLetter Y u) w * Y u).trace) :
    (A * indexWord (arcRootLetter X u) l * X u).trace =
    (B * indexWord (arcRootLetter Y u) l * Y u).trace := by
  induction l generalizing A B with
  | nil => exact he [] rfl (by simp)
  | cons e l ih =>
    let P := indexWord (arcRootLetter X u) l
    let Q := indexWord (arcRootLetter Y u) l
    let K : Submodule ℂ (Sq I × Sq J) :=
      { carrier := {z | (A * z.1 * P * X u).trace = (B * z.2 * Q * Y u).trace}
        zero_mem' := by simp
        add_mem' := by
          intro v w hv hw
          simp only [Set.mem_ofPred_eq] at hv hw ⊢
          simp only [Prod.fst_add,Prod.snd_add,Matrix.mul_add,Matrix.add_mul,trace_add,hv,hw]
        smul_mem' := by
          intro c v hv
          simp only [Set.mem_ofPred_eq] at hv ⊢
          simp only [Prod.smul_fst,Prod.smul_snd,Matrix.mul_smul,Matrix.smul_mul,trace_smul,hv] }
    change (A * (arcRootLetter X u e * P) * X u).trace =
      (B * (arcRootLetter Y u e * Q) * Y u).trace
    rw [← Matrix.mul_assoc A,← Matrix.mul_assoc B]
    apply arcAlphabet_extend hx hy e.1 K _ e.2
    intro z hz
    apply ih (A * arcRootLetter X u (e.1,z)) (B * arcRootLetter Y u (e.1,z))
    intro w hw h
    have g := he ((e.1,z)::w) (by simp [hw]) (by
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hh
      · exact hz
      · exact h j hh)
    rw [Matrix.mul_assoc A,Matrix.mul_assoc B]
    exact g

def ArcFinite (X : τ → Sq I) (Y : τ → Sq J) (u : τ) : Prop :=
  ∀ w : List (τ × ℤ), w.length ≤ arcBound I J →
    (∀ e ∈ w, e.2.natAbs ≤ arcBound I J) → arcRootShifted X u w = arcRootShifted Y u w

theorem arcAlphabet_all (hx : (X u).PosDef) (hy : (Y u).PosDef)
    (he : ArcFinite X Y u) : ∀ w, arcRootShifted X u w = arcRootShifted Y u w := by
  apply arcTaylorCut_shifted
  intro l hl
  have h := arcAlphabet_fixed hx hy l 1 1 (fun w hw h => by
    rw [Matrix.one_mul,Matrix.one_mul]
    exact he w (hw.le.trans hl) h)
  rwa [Matrix.one_mul,Matrix.one_mul] at h

theorem arcFinite_iff (u : τ) (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i)) :
    ArcFinite X Y u ↔ Exact X Y ∧ Exact Y X :=
  ⟨fun he => arcRootShifted_recovery hx hy (arcAlphabet_all (hx u).1 (hy u).1 he),
    fun h w _ _ => arcRootShifted_necessary u hx hy h.1 h.2 w⟩

end QuantumCommon
