import CtInstrument

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory Finset Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder ENNReal Kronecker
variable {T I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : T → Sq I} {Y : T → Sq J}


variable [Fintype D] [DecidableEq D] {B : D → Sq J} {k m : ℕ}

omit [Fintype J] [DecidableEq J] [DecidableEq D] in
theorem sum_tensor (B : D → Sq J) (m : ℕ) :
    ∑ w : Fin m → D, SlotTensor (B ∘ w) = tensorPowerMat (∑ a, B a) m := by
  ext x y
  simp only [Matrix.sum_apply,Matrix.of_apply,Function.comp_apply,tensorPowerMat_apply,
    Fintype.prod_sum]

omit [DecidableEq D] in
theorem slot_resolution (hb : Slots Y B) (m : ℕ) :
    ∑ w : Fin m → D, SlotTensor (B ∘ w) = 1 := by
  rw [sum_tensor,hb.sum]
  ext x y
  rw [tensorPowerMat_apply,Matrix.one_apply]
  by_cases he : x = y
  · subst y; simp
  obtain ⟨j,hj⟩ := Function.ne_iff.mp he
  rw [ite_eq_right he]
  exact prod_eq_zero (mem_univ j) (by simp [hj])

omit [DecidableEq D] in
theorem slot_projection (hb : Slots Y B) (w : Fin m → D) :
    (SlotTensor (B ∘ w))ᴴ = SlotTensor (B ∘ w) ∧
    SlotTensor (B ∘ w) * SlotTensor (B ∘ w) = SlotTensor (B ∘ w) := by
  simp only [slot_tensor_star,slot_tensor_mul,Function.comp_def,hb.adj,hb.idem,and_self]

omit [Fintype D] [DecidableEq D] [DecidableEq J] in
theorem slot_condition (B : D → Sq J) (Z : Sq J) (p : D → ℝ) (R : D → Sq J)
    (h : ∀ a, B a * Z * B a = (p a : ℂ) • R a) (w : Fin m → D) :
    SlotTensor (B ∘ w) * tensorPowerMat Z m * SlotTensor (B ∘ w) =
      (law p m w : ℂ) • SlotTensor (R ∘ w) := by
  rw [show tensorPowerMat Z m = SlotTensor (fun _ => Z) from by
    ext; rw [tensorPowerMat_apply]; rfl,slot_tensor_mul,slot_tensor_mul]
  ext x y
  simp [h,law,prod_mul_distrib]

omit [DecidableEq D] in
theorem read_words (hb : Slots Y B) {Z : T → Sq J} {z : T → D → ℝ}
    {ρ : T → D → Sq J} (h : ∀ i a, B a * Z i * B a = (z i a : ℂ) • ρ i a)
    (hx : Exact X (fun i => tensorPowerMat (Z i) m)) :
    ∃ P : (Fin m → D) → CPMap I (Fin m → J), (∑ w, (P w).krausSum) = 1 ∧
    ∀ w i, (P w).apply (X i) = (law (z i) m w : ℂ) • SlotTensor (ρ i ∘ w) := by
  obtain ⟨L,hL⟩ := hx
  let E := fun w : Fin m → D => SlotTensor (B ∘ w)
  have he (w) : (E w)ᴴ = E w := (slot_projection hb w).1
  have hi (w) : E w * E w = E w := (slot_projection hb w).2
  let Q : (Fin m → D) → CPMap (Fin m → J) (Fin m → J) := fun w => ⟨1,fun _ => E w⟩
  have hq (w) : (Q w).krausSum = E w := by simp [Q,CPMap.krausSum,he,hi]
  choose P hp ha using fun w => chain_cp L.toCPMap (Q w)
  refine ⟨P,?_,?_⟩
  · simp_rw [hp,hq]
    rw [back_sum,show (∑ w, E w) = 1 from slot_resolution hb m,back_one]
    exact L.trace_preserving
  intro w i
  rw [ha,show L.toCPMap.apply (X i) = _ from hL i]
  simp only [Q,CPMap.apply,Fintype.sum_unique,he]
  exact (slot_condition B (Z i) (z i) (ρ i) (h i) w)

omit [Fintype D] [DecidableEq D] in
theorem read_keep (P : (Fin m → D) → CPMap I (Fin m → J))
    {z : T → D → ℝ} {ρ : T → D → Sq J} (hr : ∀ i a, IsQuantumState (ρ i a))
    (h : ∀ w i, (P w).apply (X i) = (law (z i) m w : ℂ) • SlotTensor (ρ i ∘ w))
    (w : Fin m → D) (g : Fin k ↪ Fin m) :
    ∃ Q : CPMap I (Fin k → J), Q.krausSum = (P w).krausSum ∧
    ∀ i, Q.apply (X i) = (law (z i) m w : ℂ) • SlotTensor (ρ i ∘ (w ∘ g)) := by
  obtain ⟨L,hL⟩ := select_exact g (fun i => ρ i ∘ w) (fun i j => (hr i _).2)
  obtain ⟨Q,hQ,hq⟩ := chain_tp (P w) L
  exact ⟨Q,hQ,fun i => by rw [hq,h,L.apply_smul,hL]; rfl⟩

end CentralTargetRates
