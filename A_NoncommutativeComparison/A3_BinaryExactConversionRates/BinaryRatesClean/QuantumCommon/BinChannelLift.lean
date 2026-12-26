import QuantumCommon.BinChannelPost
import QuantumCommon.BinTensor
import QuantumCommon.BinInterpolation

/-! Return of the binomial register when the middle system is discarded. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1200000

variable {H G W E : Type} [Fintype H] [Fintype G] [Fintype W] [Fintype E]
  [DecidableEq H] [DecidableEq G] [DecidableEq W] [DecidableEq E]
  {A : Sq H} {B : Sq G} {J : Matrix H W ℂ} {V : Matrix (G × E) W ℂ}

omit [Fintype H] [DecidableEq H] [DecidableEq W] in
theorem binChannel_lift_apply (N : ℕ) (J : Matrix H W ℂ) (X : Sq W) :
    binLift N J * X * (binLift N J)ᴴ = (J * X * Jᴴ) ⊗ₖ vecProj (binAnchor N) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [kroneckerMap_apply, Matrix.mul_apply, binLift, Matrix.of_apply,
    conjTranspose_apply, star_mul, vecProj_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

omit [DecidableEq H] in
theorem binChannel_product_state (N : ℕ) (hA : IsQuantumState A) :
    IsQuantumState (binProduct N A) := by
  have h := binAux_state N
  exact ⟨hA.1.kronecker h.1.posSemidef, by rw [binProduct, trace_kronecker, hA.2, h.2, one_mul]⟩

def binChannel_middle (G E : Type) [Fintype G] [DecidableEq G] [Fintype E]
    [DecidableEq E] (N : ℕ) :
    CPTPMap ((G × E) × Fin (N+1)) (G × Fin (N+1)) :=
  kronChannel (binChannel_drop G E) (CPTPMap.id _)

theorem binChannel_middle_anchor (N : ℕ) (hV : Vᴴ * V = 1) (X : Sq W) :
    (binChannel_middle G E N).apply (binLift N V * X * (binLift N V)ᴴ) =
      (CPTPMap.ofIsometry V hV).apply X ⊗ₖ vecProj (binAnchor N) := by
  rw [binChannel_middle, binChannel_lift_apply, kron_apply, binChannel_drop_iso hV, CPTPMap.id_apply]

theorem binChannel_middle_product (N : ℕ) (B : Sq G) (c : ℝ) :
    (binChannel_middle G E N).apply (binProduct N ((c:ℂ) • (B ⊗ₖ (1 : Sq E)))) =
      ((c * Fintype.card E : ℝ):ℂ) • binProduct N B := by
  rw [binChannel_middle, binProduct, kron_apply, CPTPMap.id_apply, CPTPMap.apply_smul,
    binChannel_drop_tensor, trace_one, smul_smul, Complex.ofReal_mul, Complex.ofReal_natCast]
  ext i j
  simp only [binProduct, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

lemma binChannel_middle_order {Y : Sq (G × E)} {c : ℝ}
    (htr : ((c:ℂ) • B - (binChannel_drop G E).apply Y).PosSemidef) (N : ℕ) :
    ((c:ℂ) • binProduct N B -
      (binChannel_middle G E N).apply (binProduct N Y)).PosSemidef := by
  rw [binChannel_middle, binProduct, binProduct, kron_apply, CPTPMap.id_apply]
  have he : (c:ℂ) • (B ⊗ₖ realDiag (binAux N)) -
      (binChannel_drop G E).apply Y ⊗ₖ realDiag (binAux N) =
      ((c:ℂ) • B - (binChannel_drop G E).apply Y) ⊗ₖ realDiag (binAux N) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply]
    ring
  rw [he]
  exact htr.kronecker (binAux_state N).1.posSemidef

/-- Only the partial trace of the comparison matrix is charged. No product
    structure of that matrix with respect to the environment is needed. -/
theorem binChannel_lift_marginal (hA : IsQuantumState A) (hB : IsQuantumState B)
    {c : ℝ} (hc : 1 ≤ c) (hJ : Jᴴ * J = 1) (hV : Vᴴ * V = 1)
    {Y : Sq (G × E)} (hY : Y.PosSemidef)
    (htr : ((c:ℂ) • B - (binChannel_drop G E).apply Y).PosSemidef) {N : ℕ}
    (h : ∀ t : ℝ, 0 < t → (binTest N A J t - binTest N Y V t).PosSemidef) :
    ∃ T : CPTPMap (H × Fin (N+1)) (G × Fin (N+1)),
      (∀ X : Sq W, T.apply ((J * X * Jᴴ) ⊗ₖ vecProj (binAnchor N)) =
        (CPTPMap.ofIsometry V hV).apply X ⊗ₖ vecProj (binAnchor N)) ∧
      LoewnerLE (T.apply (binProduct N A)) ((c:ℂ) • binProduct N B) := by
  have ha := binChannel_product_state N hA
  have hb := binChannel_product_state N hB
  have hy : (binProduct N Y).PosSemidef := hY.kronecker (binAux_state N).1.posSemidef
  have hj := (binLift_gram N J).trans hJ
  have hv := (binLift_gram N V).trans hV
  obtain ⟨K, hk, hK, hd⟩ := (binInterpolation ha.1 hy hj).mp h
  have hd' := (binChannel_middle G E N).apply_posSemidef hd
  rw [CPTPMap.apply_sub] at hd'
  have he := (binChannel_middle_order htr N).add hd'
  rw [sub_add_sub_cancel] at he
  obtain ⟨T, ht, hm⟩ := binChannel_post (binChannel_middle G E N) ha hb
    hc (hj.trans hv.symm) hk hK he
  refine ⟨T, fun X => ?_, hm⟩
  rw [← binChannel_lift_apply, ht, binChannel_middle_anchor N hV]

/-- Once the common subspace comparison holds, a single physical channel
    returns the anchor on every matrix unit and the auxiliary is included
    inside the domination inequality. -/
theorem binChannel_lift [Nonempty E] (hA : IsQuantumState A) (hB : IsQuantumState B)
    {c : ℝ} (hc : 1 ≤ c) (hJ : Jᴴ * J = 1) (hV : Vᴴ * V = 1) {N : ℕ}
    (h : ∀ t : ℝ, 0 < t → (binTest N A J t -
      binTest N ((c:ℂ) • (B ⊗ₖ (1 : Sq E))) V t).PosSemidef) :
    ∃ T : CPTPMap (H × Fin (N+1)) (G × Fin (N+1)),
      (∀ X : Sq W, T.apply ((J * X * Jᴴ) ⊗ₖ vecProj (binAnchor N)) =
        (CPTPMap.ofIsometry V hV).apply X ⊗ₖ vecProj (binAnchor N)) ∧
      LoewnerLE (T.apply (binProduct N A))
        (((c * Fintype.card E : ℝ):ℂ) • binProduct N B) := by
  have hc' : (0:ℂ) ≤ (c:ℂ) := by exact_mod_cast (zero_le_one.trans hc)
  apply binChannel_lift_marginal hA hB (binChannel_factor E hc) hJ hV
    ((hB.1.kronecker PosSemidef.one).smul hc') _ h
  rw [CPTPMap.apply_smul, binChannel_drop_tensor, trace_one, smul_smul,
    Complex.ofReal_mul, Complex.ofReal_natCast, sub_self]
  exact PosSemidef.zero

end QuantumCommon
