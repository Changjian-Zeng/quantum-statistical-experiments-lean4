import SpcPrune

namespace SupportCompletion
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open scoped Classical
variable {T D I : Type} [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]
  [Fintype I] [DecidableEq I] 

theorem linear_repair (X : T → Sq I) (hx : ∀ i, IsQuantumState (X i))
    (P Y : T → Sq D) (hp : ∀ i, P i * P i = P i) (hy : ∀ i, P i * Y i = Y i) (σ : Sq D) :
    ∃ C B : ℝ, 1 ≤ C ∧ 1 ≤ B ∧ ∀ (n m k l : ℕ), 1 ≤ n → Fintype.card T * k ≤ l+1 →
    ∀ e : ℝ, 0 ≤ e → e ≤ 1 →
    ∀ (V : CPMap (Fin n → I) (Fin m → D)),
    (∀ i, V.apply (Tens n (X i)) = Tens m (mixedRows Y σ (1-e) i)) →
    ∃ W : Matrix (Fin V.krausLen × (Fin m → D)) (Fin n → I) ℂ,
      ‖W-KCol V‖ ≤ (Fintype.card T + (1:ℝ))^m * (C^n * √(B^m*e^k)) ∧
      ∀ i, RareProj (P i) m l * (bundle W).apply (Tens n (X i)) = (bundle W).apply (Tens n (X i)) := by
  obtain ⟨R,hR⟩ := adaptive P hp
  obtain ⟨C,hC,hc⟩ := trim_column_bound X hx
  obtain ⟨B,hB,hb⟩ := single_bound Y σ R
  refine ⟨C,B,hC,hB,?_⟩
  intro n m k l hn hl e he he' V hv
  obtain ⟨A,ha,hh,hr⟩ := hR m (fun _ => k)
  let s (w : Paths T m) := univ.filter (fun i => k ≤ HitCount (P i) (A w))
  let M (w : Paths T m) := ((1:Sq (Fin V.krausLen)) ⊗ₖ SlotTensor (A w)) * KCol V
  let E w := SpanCut X n (s w)
  have hu : ∑ w, M w = KCol V := by
    have H : (∑ w, ((1:Sq (Fin V.krausLen)) ⊗ₖ SlotTensor (A w))) = 1 := by
      have G : (1:Sq (Fin V.krausLen)) ⊗ₖ (∑ w, SlotTensor (A w)) = 1 := by
        rw [ha,one_kronecker_one]
      rw [← G]
      ext a b
      simp [kroneckerMap_apply,Matrix.sum_apply,Finset.mul_sum]
    unfold M
    rw [← Matrix.sum_mul,H,Matrix.one_mul]
  refine ⟨∑ w, M w * (1-E w),?_,?_⟩
  · have ht (w) : ‖M w * E w‖ ≤ C^n * √(B^m * e^k) := by
      apply hc n hn (s w) _ _ _ (by positivity)
      intro i hi
      have hi' : k ≤ HitCount (P i) (A w) := (mem_filter.mp hi).2
      unfold M
      rw [effect_read, bundle_undo]
      change ((SlotTensor (A w))ᴴ * SlotTensor (A w) * V.apply (Tens n (X i))).trace.re ≤ _
      rw [hv]
      unfold mixedRows
      rw [sub_sub_cancel]
      apply word_tail _ _ _ _ (hy i) _ _ hB he he' hi'
      · intro j
        obtain ⟨s,a,h⟩ := hr w j
        rw [h]
        exact (hb s a i).1
      intro j
      obtain ⟨s,a,h⟩ := hr w j
      rw [h]
      exact (hb s a i).2
    simpa [Paths,Fintype.card_fun,add_comm] using trunc_delta M _ E hu ht
  intro i
  apply bundle_fix
  rw [Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_mul]
  exact Finset.sum_congr rfl fun w _ =>
    path_fix P X k l hl (A w) (hh w) _ (s w) (fun j hj => mem_filter.mpr ⟨mem_univ _,hj⟩) i

end SupportCompletion
