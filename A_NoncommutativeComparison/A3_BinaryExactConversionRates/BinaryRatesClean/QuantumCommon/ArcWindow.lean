import QuantumCommon.ArcReduce

/-! The tensor degree controls both tests through the dimensions of
permutation-invariant algebras. The bound is polynomial at fixed local
dimensions. This does not bound the number of all candidate words. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Module BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1400000
variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {u : τ}

private def arcTravel : List Bool → ℤ
  | [] => 0
  | a :: l => (if a then 1 else -1) + arcTravel l

private theorem arcTravel_le (l : List Bool) : (arcTravel l).natAbs ≤ l.length := by
  induction l with
  | nil => decide
  | cons a l ih =>
    rw [arcTravel,List.length_cons]
    split <;> omega

private theorem arcTravel_surj (z : ℤ) : ∃ l, arcTravel l = z := by
  induction z using Int.induction_on with
  | zero => exact ⟨[],rfl⟩
  | succ i ih =>
    obtain ⟨l,e⟩ := ih
    exact ⟨true::l,by rw [arcTravel,e]; simp [add_comm]⟩
  | pred i ih =>
    obtain ⟨l,e⟩ := ih
    exact ⟨false::l,by rw [arcTravel,e]; simp; omega⟩

theorem arcWindow_extend (hx : (X u).PosDef) (hy : (Y u).PosDef) (i : τ)
    {D : ℕ} {S : Submodule ℂ (Sq I × Sq J)} (hd : finrank ℂ S ≤ D)
    (hm : ∀ w, (indexWord (arcRootLetter X u) w,indexWord (arcRootLetter Y u) w) ∈ S)
    (K : Submodule ℂ (Sq I × Sq J))
    (hk : ∀ z : ℤ, z.natAbs ≤ D →
      (arcRootLetter X u (i,z),arcRootLetter Y u (i,z)) ∈ K)
    (z : ℤ) : (arcRootLetter X u (i,z),arcRootLetter Y u (i,z)) ∈ K := by
  let w := fun l => (arcRootLetter X u (i,arcTravel l),arcRootLetter Y u (i,arcTravel l))
  let T : Bool → Sq I × Sq J →ₗ[ℂ] Sq I × Sq J := fun a =>
    { toFun := fun p => (arcRootShift (X u) (if a then 1 else -1) p.1,
        arcRootShift (Y u) (if a then 1 else -1) p.2)
      map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add,arcRootShift,Matrix.mul_add,Matrix.add_mul]; rfl
      map_smul' := by intros; simp only [Prod.smul_fst,Prod.smul_snd,arcRootShift,Matrix.mul_smul,Matrix.smul_mul]; rfl }
  have he (a : Bool) (l : List Bool) : w (a::l) = T a (w l) := by
    let b : ℤ := if a then 1 else -1
    have g {A : Type} [Fintype A] [DecidableEq A] {Z : τ → Sq A} (h : (Z u).PosDef) :
        arcRootLetter Z u (i,b+arcTravel l) = arcRootShift (Z u) b (arcRootLetter Z u (i,arcTravel l)) := by
      simp only [arcRootLetter,arcRootShift,Int.cast_add,
        show ((b:ℝ)+arcTravel l)/2 = b/2 + arcTravel l/2 by ring,
        show -((b:ℝ)+arcTravel l)/2 = -(arcTravel l:ℝ)/2 + -b/2 by ring,mpow_add h,Matrix.mul_assoc]
    exact Prod.ext (g (Z:=X) hx) (g (Z:=Y) hy)
  obtain ⟨l,rfl⟩ := arcTravel_surj z
  apply arcReduce_linear w T he K S hd _ _ l
  · intro m
    simpa only [indexWord,List.map_singleton,List.prod_singleton] using hm [(i,arcTravel m)]
  · exact fun m hl => hk _ ((arcTravel_le m).trans hl)

/-- Restricting shifts loses no information even if one prescribes the
length before choosing the shifts. -/
theorem arcWindow_fixed (hx : (X u).PosDef) (hy : (Y u).PosDef)
    {D : ℕ} {S : Submodule ℂ (Sq I × Sq J)} (hd : finrank ℂ S ≤ D)
    (hm : ∀ w, (indexWord (arcRootLetter X u) w,indexWord (arcRootLetter Y u) w) ∈ S)
    (l : List (τ × ℤ)) (A : Sq I) (B : Sq J)
    (he : ∀ w : List (τ × ℤ), w.length = l.length →
      (∀ e ∈ w, e.2.natAbs ≤ D) →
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
    apply arcWindow_extend hx hy e.1 hd hm K _ e.2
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

def ArcBlockWindow (X : τ → Sq I) (Y : τ → Sq J) (u : τ) (q p : ℕ) : Prop :=
  ∀ w : List (τ × ℤ), w.length ≤ arcPoly I J q p →
    (∀ e ∈ w, e.2.natAbs ≤ arcPoly I J q p) →
    arcRootShifted X u w ^ q = arcRootShifted Y u w ^ p

theorem arcWindow_iff (u : τ) (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    (q p : ℕ) : ArcBlockWindow X Y u q p ↔ plainBlocks X Y q p ∧ plainBlocks Y X p q := by
  let A := fun i => tensorPowerMat (X i) q
  let B := fun i => tensorPowerMat (Y i) p
  have ha : ∀ i, State (A i) := arcSlackShift_state hx q
  have hb : ∀ i, State (B i) := arcSlackShift_state hy p
  have hz (w : List (τ × ℤ)) :
      arcRootShifted A u w = arcRootShifted B u w ↔
      arcRootShifted X u w ^ q = arcRootShifted Y u w ^ p := by
    unfold A B
    rw [arcSlackShift_power u (hx u).1,arcSlackShift_power u (hy u).1]
  have hm (w : List (τ × ℤ)) :
      (indexWord (arcRootLetter A u) w,indexWord (arcRootLetter B u) w) ∈ arcPolySpace I J q p :=
    ⟨arcPoly_word (hx u).1 q w,arcPoly_word (hy u).1 p w⟩
  have hd := arcPoly_dim I J q p
  change _ ↔ Exact A B ∧ Exact B A
  rw [← arcRootShifted_iff u ha hb]
  refine ⟨fun h => ?_,fun h w _ _ => (hz w).mp (h w)⟩
  apply arcReduce_index (arcRootLetter A u) (arcRootLetter B u) (A u) (B u) _ hd hm
  intro l hl
  have e := arcWindow_fixed (ha u).1 (hb u).1 hd hm l 1 1 (fun w hw g => by
    rw [Matrix.one_mul,Matrix.one_mul]
    exact (hz w).mpr (h w (hw.le.trans hl) g))
  rwa [Matrix.one_mul,Matrix.one_mul] at e

end QuantumCommon
