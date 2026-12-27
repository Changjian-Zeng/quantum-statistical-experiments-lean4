import NobBalChannels

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D T B E S : Type} [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype S] [DecidableEq S] {m g : ℕ}

theorem balance_reorder (M : CPMap (E × ((Fin m → D) × B) × S) (Fin m → D))
    (R : T → Sq (Fin m → D)) (L : T → Sq (E × ((Fin m → D) × B) × S))
    (hg : ∀ k, slotDegree g ((M.kraus k).submatrix id (balOrd _ _ _ _)))
    (hs : ∀ k i, R i * M.kraus k * L i = M.kraus k * L i) :
    ∃ N : CPMap ((Fin m → D) × E × B × S) (Fin m → D),
      N.krausSum = M.krausSum.submatrix (balOrd _ _ _ _) (balOrd _ _ _ _) ∧
      krausDegree g N ∧
      (∀ k i, R i * N.kraus k * (L i).submatrix (balOrd _ _ _ _) (balOrd _ _ _ _) =
        N.kraus k * (L i).submatrix (balOrd _ _ _ _) (balOrd _ _ _ _)) ∧
      ∀ X, N.apply (X.submatrix (balOrd _ _ _ _) (balOrd _ _ _ _)) = M.apply X := by
  let e := balOrd (Fin m → D) E B S
  let r := Equiv.refl (Fin m → D)
  refine ⟨⟨M.krausLen, fun i => (M.kraus i).submatrix r e⟩,?_,hg,?_,?_⟩
  · simp only [CPMap.krausSum,conjTranspose_submatrix,submatrix_mul_equiv]
    ext x y
    simp [Matrix.sum_apply,e]
  · intro k i
    have h := congrArg (fun A : Matrix (Fin m → D) (E × ((Fin m → D) × B) × S) ℂ =>
      A.submatrix r e) (hs k i)
    change R i * (M.kraus k).submatrix r e * (L i).submatrix e e =
      (M.kraus k).submatrix r e * (L i).submatrix e e
    rw [Matrix.mul_assoc,submatrix_mul_equiv]
    rw [Matrix.mul_assoc] at h
    convert h using 1
    exact submatrix_mul_equiv (R i) (M.kraus k * L i) r r e
  intro X
  simp only [CPMap.apply,e,conjTranspose_submatrix,submatrix_mul_equiv]
  rfl

theorem balance_reorder_channel (M : CPTPMap (E × ((Fin m → D) × B) × S) (Fin m → D))
    (R : T → Sq (Fin m → D)) (L : T → Sq (E × ((Fin m → D) × B) × S))
    (hg : ∀ k, slotDegree g ((M.kraus k).submatrix id (balOrd _ _ _ _)))
    (hs : ∀ k i, R i * M.kraus k * L i = M.kraus k * L i) :
    ∃ N : CPTPMap ((Fin m → D) × E × B × S) (Fin m → D),
      krausDegree g N.toCPMap ∧
      (∀ k i, R i * N.kraus k * (L i).submatrix (balOrd _ _ _ _) (balOrd _ _ _ _) =
        N.kraus k * (L i).submatrix (balOrd _ _ _ _) (balOrd _ _ _ _)) ∧
      ∀ X, N.apply (X.submatrix (balOrd _ _ _ _) (balOrd _ _ _ _)) = M.apply X := by
  obtain ⟨N,hN,hn,hk,he⟩ := balance_reorder M.toCPMap R L hg hs
  rw [show M.krausSum = 1 from M.trace_preserving,submatrix_one_equiv] at hN
  exact ⟨⟨N,hN⟩,hn,hk,he⟩

theorem balance_complete (M N : CPMap (E × ((Fin m → D) × B) × S) (Fin m → D))
    (R : T → Sq (Fin m → D)) (L : T → Sq (E × ((Fin m → D) × B) × S)) (H : Sq E)
    (hm : M.krausSum = H ⊗ₖ (1:Sq (((Fin m → D) × B) × S)))
    (hn : N.krausSum = (1-H) ⊗ₖ (1:Sq (((Fin m → D) × B) × S)))
    (hg : ∀ k, slotDegree g ((M.kraus k).submatrix id (balOrd _ _ _ _)))
    (hg' : ∀ k, slotDegree g ((N.kraus k).submatrix id (balOrd _ _ _ _)))
    (hs : ∀ k i, R i * M.kraus k * L i = M.kraus k * L i)
    (hs' : ∀ k i, R i * N.kraus k * L i = N.kraus k * L i) :
    ∃ K : CPTPMap (E × ((Fin m → D) × B) × S) (Fin m → D),
      (∀ k, slotDegree g ((K.kraus k).submatrix id (balOrd _ _ _ _))) ∧
      (∀ k i, R i * K.kraus k * L i = K.kraus k * L i) ∧
      ∀ X, K.apply X = M.apply X + N.apply X := by
  let e := (Fintype.equivFin (Fin M.krausLen ⊕ Fin N.krausLen)).symm
  let V := Sum.elim M.kraus N.kraus
  let P : CPMap (E × ((Fin m → D) × B) × S) (Fin m → D) := ⟨_,fun k => V (e k)⟩
  have h : P.krausSum = 1 := by
    have eq := e.sum_comp (fun k => (V k)ᴴ * V k)
    rw [Fintype.sum_sum_type] at eq
    refine eq.trans ?_
    change M.krausSum + N.krausSum = 1
    rw [hm,hn,← add_kronecker,add_sub_cancel,one_kronecker_one]
  refine ⟨⟨P,h⟩,?_,?_,?_⟩
  · intro k
    change slotDegree g ((V (e k)).submatrix id (balOrd _ _ _ _))
    cases e k with
    | inl l => exact hg l
    | inr l => exact hg' l
  · intro k i
    change R i * V (e k) * L i = V (e k) * L i
    cases e k with
    | inl l => exact hs l i
    | inr l => exact hs' l i
  intro X
  have eq := e.sum_comp (fun k => V k * X * (V k)ᴴ)
  rw [Fintype.sum_sum_type] at eq
  exact eq

end NonorthogonalBalancing
