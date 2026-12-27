import SpcOverlap

namespace SupportCompletion
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D T : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype T] [DecidableEq T] [Nonempty T] {m : ℕ}

omit [DecidableEq D] [DecidableEq T] in
theorem pair_choice (P Y : T → Sq D) (hy : ∀ i, P i * Y i = Y i)
    (hm : m = 2 * Fintype.card T) (A B : Fin m → Sq D)
    (ha : validWord P (fun _ => 1) A) (hb : validWord P (fun _ => 1) B) :
    ∃ (U V : Sq (Fin m → D)) (x y : D → ℂ),
      Uᴴ * V = (SlotTensor A)ᴴ * SlotTensor B ∧ star x ⬝ᵥ y ≠ 0 ∧
      (∀ i, U * Tens m (Y i) = 0 ∨ P i *ᵥ x = x) ∧
      ∀ i, V * Tens m (Y i) = 0 ∨ P i *ᵥ y = y := by
  classical
  by_cases e : (SlotTensor A)ᴴ * SlotTensor B = 0
  · obtain ⟨d⟩ := ‹Nonempty D›
    let x : D → ℂ := Pi.single d 1
    exact ⟨0,0,x,x,by simp [e],by simp [x,dotProduct,Pi.single_apply],by simp,by simp⟩
  obtain ⟨b,hh,hu⟩ := paired_mask P Y hy A ha
  obtain ⟨c,hc,hv⟩ := paired_mask P Y hy B hb
  obtain ⟨j,hj,hk⟩ := shared_site b c (by omega)
  obtain ⟨u,v,hp⟩ := tensor_pair A B e j
  refine ⟨_,_,_,_,rfl,hp,fun i => (hu i).imp_right ?_,fun i => (hv i).imp_right ?_⟩
  · intro h
    exact congrArg (fun M : Sq D => M.col u) (h j hj)
  intro h
  exact congrArg (fun M : Sq D => M.col v) (h j hk)

abbrev Pairs (T : Type) [Fintype T] :=
  Paths T (2 * Fintype.card T) × Paths T (2 * Fintype.card T)

theorem side_pairs (P Y : T → Sq D) (hp : ∀ i, P i * P i = P i)
    (hy : ∀ i, P i * Y i = Y i) :
    ∃ (U V : Pairs T → Sq (Fin (2*Fintype.card T) → D)) (x y : Pairs T → D → ℂ),
      (∑ a, (U a)ᴴ * V a) = 1 ∧ (∀ a, star (x a) ⬝ᵥ y a ≠ 0) ∧
      (∀ a i, U a * Tens (2*Fintype.card T) (Y i) = 0 ∨ P i *ᵥ x a = x a) ∧
      ∀ a i, V a * Tens (2*Fintype.card T) (Y i) = 0 ∨ P i *ᵥ y a = y a := by
  obtain ⟨_,h⟩ := adaptive P hp
  obtain ⟨A,hs,ha,_⟩ := h (2*Fintype.card T) (fun _ => 1)
  choose U V x y he hxy hu hv using fun a : Pairs T =>
    pair_choice P Y hy rfl (A a.1) (A a.2) (ha a.1) (ha a.2)
  refine ⟨U,V,x,y,?_,hxy,hu,hv⟩
  simp only [he,Fintype.sum_prod_type,← Matrix.mul_sum,hs,Matrix.mul_one,
    ← Matrix.conjTranspose_sum,conjTranspose_one]

end SupportCompletion
