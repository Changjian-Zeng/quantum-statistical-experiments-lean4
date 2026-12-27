import SupportCompletion

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert CentralTargetRates SupportCompletion
open DirectionalCalibration SymmetricCondition Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ENNReal

variable {m n k l : ℕ} {r a : ℝ} {T I D : Type}
    [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {X : T → Sq I} {Y P : T → Sq D} {σ : Sq D} {A B : Set T}
local notation "W" => Fin m → D
local notation "R" => Fin n → I

theorem cross_hit (V : Fin m → Sq D) (P : Sq D) (h : l+1 ≤ HitCount P V)
    (S : Finset (Fin m)) (hs : S.card ≤ l) :
    SlotTensor V * SlotTensor (fun j => if j ∈ S then 1 else P) = 0 := by
  classical
  have hv : ∃ j ∉ S, V j * P = 0 := by
    by_contra! hh
    have hh' : HitCount P V ≤ S.card := by
      have he : S.card = ∑ j : Fin m, if j ∈ S then 1 else 0 := by
        simp
      rw [he]
      refine sum_le_sum fun j _ => ?_
      by_cases hj : j ∈ S
      · rw [ite_eq_left hj]
        split <;> simp
      rw [ite_eq_right (hh j hj),ite_eq_right hj]
    omega
  obtain ⟨j,hj,hv⟩ := hv
  rw [slot_tensor_mul]
  ext
  apply prod_eq_zero (mem_univ j)
  simp [hj,hv]

theorem cross_kill (V : Fin m → Sq D) (P : Sq D) (h : l+1 ≤ HitCount P V) :
    rareSpace P m l ≤ LinearMap.ker (SlotTensor V).mulVecLin := by
  apply iSup_le
  intro S
  apply iSup_le
  intro hs
  rintro _ ⟨z,rfl⟩
  rw [LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,
    cross_hit V P h S hs,Matrix.zero_mulVec]

variable [Fintype T]
theorem cross_mask (V : Fin m → Sq D) (hv : validWord P (fun _ => l+1) V)
    (x : W → ℂ) (hx : ∀ i ∈ A, x ∈ rareSpace (P i) m l)
    (hn : SlotTensor V *ᵥ x ≠ 0) :
    ∃ b : Fin m → ℕ, (∑ j, b j) ≤ Fintype.card T * (l+1) ∧
      ∀ i ∈ A, ∀ j, b j = 0 → P i * V j = V j := by
  obtain ⟨b,hb⟩ := hv
  have hf (i : T) (hi : i ∈ A) :=
    (hb i).resolve_left (fun h => hn (LinearMap.mem_ker.mp (cross_kill V (P i) h (hx i hi))))
  rcases A.eq_empty_or_nonempty with he|⟨i,hi⟩
  · subst A
    exact ⟨fun _ => 0,by simp,by simp⟩
  exact ⟨b,by simpa using (hf i hi).1.le,fun j hj => (hf j hj).2⟩

theorem cross_pair {x y : W → ℂ} (hx : ∀ i ∈ A, x ∈ rareSpace (P i) m l)
    (hy : ∀ i ∈ B, y ∈ rareSpace (P i) m l)
    (hm : 2 * (Fintype.card T * (l+1)) < m) (V U : Fin m → Sq D)
    (hv : validWord P (fun _ => l+1) V) (hu : validWord P (fun _ => l+1) U)
    (hn : star (SlotTensor V *ᵥ x) ⬝ᵥ (SlotTensor U *ᵥ y) ≠ 0) :
    Crosses P A B := by
  obtain ⟨b,hb,hv'⟩ := cross_mask V hv x hx (by intro he; simp [he] at hn)
  obtain ⟨c,hc,hu'⟩ := cross_mask U hu y hy (by intro he; simp [he] at hn)
  obtain ⟨j,hj,hk⟩ := shared_site b c (by omega)
  have he : (SlotTensor V)ᴴ * SlotTensor U ≠ 0 := by
    intro h
    rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,h,
      Matrix.zero_mulVec,dotProduct_zero] at hn
    exact hn rfl
  obtain ⟨v,u,hn'⟩ := tensor_pair V U he j
  refine ⟨(V j).col v,(U j).col u,fun i hi => ?_,fun i hi => ?_,hn'⟩
  · exact ⟨(V j).col v,congrArg (fun M : Sq D => M.col v) (hv' i hi j hj)⟩
  exact ⟨(U j).col u,congrArg (fun M : Sq D => M.col u) (hu' i hi j hk)⟩

theorem cross_adaptive [DecidableEq T] (hp : ∀ i, P i * P i = P i)
    {x y : W → ℂ} (hx : ∀ i ∈ A, x ∈ rareSpace (P i) m l)
    (hy : ∀ i ∈ B, y ∈ rareSpace (P i) m l)
    (hm : 2 * (Fintype.card T * (l+1)) < m) (hn : star x ⬝ᵥ y ≠ 0) :
    Crosses P A B := by
  obtain ⟨_,hr⟩ := adaptive P hp
  obtain ⟨V,hs,hv,_⟩ := hr m (fun _ => l+1)
  have hf (z : W → ℂ) : (∑ w, SlotTensor (V w) *ᵥ z) = z := by
    rw [← Matrix.sum_mulVec,hs,Matrix.one_mulVec]
  by_contra hh
  apply hn
  calc
    _ = star (∑ w, SlotTensor (V w) *ᵥ x) ⬝ᵥ (∑ w, SlotTensor (V w) *ᵥ y) := by
      rw [hf,hf]
    _ = 0 := by
      rw [star_sum,sum_dotProduct]
      refine sum_eq_zero fun u _ => ?_
      rw [dotProduct_sum]
      exact sum_eq_zero fun v _ => by_contra fun h =>
        hh (cross_pair hx hy hm (V u) (V v) (hv u) (hv v) h)

end NoncommutingTargetRates
