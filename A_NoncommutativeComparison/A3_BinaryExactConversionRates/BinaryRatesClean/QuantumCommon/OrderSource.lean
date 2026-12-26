import QuantumCommon.CrossTarget

/-! Prediction before checking. An ordinary self-comparison supplies a
single common preparation in recursive coordinates, even with zero
probabilities or empty words. Applying the same joint channel to that
preparation and the auxiliary input yields one positive trace-preserving
map for both rows, without assuming an overlap of the auxiliary ranges. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1500000

variable {I κ : Type} [Fintype I] [DecidableEq I] [Fintype κ] [DecidableEq κ]
  {A B : Sq I} {K L : Sq κ} {x y : ℝ} {n m : ℕ}

theorem ordinary_iff_order (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (n m : ℕ) :
    plainBlocks (crossPair x y) (binaryRows A B) n m ↔
      ∃ W : Sq (IxPow I m), IsQuantumState W ∧
        (tpow A m - ((x^n:ℝ):ℂ) • W).PosSemidef ∧
        (tpow B m - ((y^n:ℝ):ℂ) • W).PosSemidef := by
  rw [cross_to_target hx hy ha hb n m,← tpow_word,← tpow_word]
  let e := recursiveWord I m
  have undo (M : Sq (IxPow I m)) : (M.submatrix e e).submatrix e.symm e.symm = M := by
    ext i j
    simp
  constructor
  · rintro ⟨W,hw,hA,hB⟩
    refine ⟨W.submatrix e.symm e.symm,
      ⟨hw.1.submatrix _, ((positiveReindex e.symm).trace_eq W).trans hw.2⟩,?_,?_⟩
    · have hh := hA.submatrix e.symm
      change (((tpow A m).submatrix e e).submatrix e.symm e.symm -
        ((x^n:ℝ):ℂ) • W.submatrix e.symm e.symm).PosSemidef at hh
      rwa [undo] at hh
    · have hh := hB.submatrix e.symm
      change (((tpow B m).submatrix e e).submatrix e.symm e.symm -
        ((y^n:ℝ):ℂ) • W.submatrix e.symm e.symm).PosSemidef at hh
      rwa [undo] at hh
  · rintro ⟨W,hw,hA,hB⟩
    exact ⟨W.submatrix e e,
      ⟨hw.1.submatrix _, ((positiveReindex e).trace_eq W).trans hw.2⟩,
      hA.submatrix e,hB.submatrix e⟩

theorem ordinary_from_order (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) {W : Sq (IxPow I m)}
    (hw : IsQuantumState W)
    (hA : (tpow A m - ((x^n:ℝ):ℂ) • W).PosSemidef)
    (hB : (tpow B m - ((y^n:ℝ):ℂ) • W).PosSemidef) :
    plainBlocks (crossPair x y) (binaryRows A B) n m :=
  (ordinary_iff_order hx hy ha hb n m).mpr ⟨W,hw,hA,hB⟩

omit [DecidableEq I] [DecidableEq κ] in
noncomputable def prepend_state (W : Sq I) (hw : IsQuantumState W) : PositiveTP κ (I × κ) where
  act :=
    { toFun := fun U => W ⊗ₖ U
      map_add' := by
        intro U V
        ext i j
        simp [kroneckerMap_apply,mul_add]
      map_smul' := by
        intro z U
        ext i j
        simp [kroneckerMap_apply,mul_left_comm] }
  positive := fun _ h => hw.1.kronecker h
  trace_eq := fun M => by change (W ⊗ₖ M).trace = M.trace; rw [trace_kronecker,hw.2,one_mul]

omit [DecidableEq I] [DecidableEq κ] in
theorem common_push {J : Type} [Fintype J] {W : Sq I} (hw : IsQuantumState W)
    (T : PositiveTP (I × κ) J) {F : Sq J} (he : T.act (A ⊗ₖ K) = F)
    {c : ℂ} (hk : K.PosSemidef) (hA : (A - c • W).PosSemidef) :
    (F - c • T.act ((prepend_state W hw).act K)).PosSemidef := by
  have eq : (A-c • W) ⊗ₖ K = A ⊗ₖ K - c • (W ⊗ₖ K) := by
    ext i j
    simp [kroneckerMap_apply,sub_mul,mul_assoc]
  have h := T.positive _ (hA.kronecker hk)
  rw [eq,map_sub,map_smul,he] at h
  exact h

theorem source_common_map (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hk : IsQuantumState K) (hl : IsQuantumState L)
    (h : fixedBlocks (crossPair x y) (binaryRows A B) (binaryRows K L) n m) :
    ∃ T : PositiveTP κ (IxPow I m × κ),
      (tpow A m ⊗ₖ K - ((x^n:ℝ):ℂ) • T.act K).PosSemidef ∧
      (tpow B m ⊗ₖ L - ((y^n:ℝ):ℂ) • T.act L).PosSemidef := by
  obtain ⟨W,hw,hX,hY⟩ := (ordinary_iff_order hx hy
    (crossLeft_state hx) (crossRight_state hy) n n).mp
    (exact_id (fun i => tensorPowerMat (crossPair x y i) n))
  obtain ⟨Φ,hΦ⟩ := exact_positive ((kept_word_iff (A := crossLeft x) (B := crossRight y)
    (C := A) (D := B) (K := K) (L := L) (n := n) (m := m)).mpr h)
  let P : PositiveTP κ (IxPow (Fin 3) n × κ) := prepend_state W hw
  refine ⟨⟨Φ.act.comp P.act, fun U hU => Φ.positive _ (P.positive U hU),
    fun U => (Φ.trace_eq _).trans (P.trace_eq U)⟩,?_,?_⟩
  · exact common_push hw Φ (hΦ 0) hk.1 hX
  · exact common_push hw Φ (hΦ 1) hl.1 hY

end QuantumCommon