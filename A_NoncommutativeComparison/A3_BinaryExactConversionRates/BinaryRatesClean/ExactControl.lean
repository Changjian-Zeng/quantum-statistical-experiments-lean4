import BridgeAudit

noncomputable section
namespace RegularBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real WindowBridge
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I U : Type} [Fintype I] [DecidableEq I] [Fintype U]
    {P : U → Sq I} {x : U → ℝ} {h L D : ℝ}

/-- The same projection family matches the anchor exactly and controls both signs below it. -/
def TightControl (P : U → Sq I) (x : U → ℝ) (h D : ℝ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (R : V → Sq I) (z : V → ℝ), ProjectionFamily R ∧
    expo P x h = expo R z h ∧ ∀ s : ℝ, 0 < s → s < h → WindowBridge.Both P R x (fun i => z i-D) s

theorem TightControl.toSource (src : TightControl P x h D) : SourceControl P x h D := by
  obtain ⟨V,fv,R,z,r,eq,both⟩ := src
  exact ⟨V,fv,R,z,r,eq.le,both⟩

theorem tight_single (p : ∀ i, 0 ≤ P i) (pt : ∑ i, P i = 1)
    (px : ∀ i, x i ∈ Set.Icc 0 L) (hp : 0 < h) (lp : 0 ≤ L) (small : h*L ≤ 1/5) :
    TightControl P x h (5*h*L^2) := by
  have le : (1:Sq I) ≤ expo P x h := by
    rw [← pt]
    refine Finset.sum_le_sum fun i _ => ?_
    exact (one_smul ℝ (P i)).symm.le.trans (smul_le_smul_of_nonneg_right
      (one_le_exp_iff.mpr (mul_nonneg hp.le (px i).1)) (p i))
  have pd : (expo P x h).PosDef := by
    simpa using Matrix.PosDef.one.add_posSemidef (Matrix.le_iff.mp le)
  obtain ⟨V,fv,v,R,H⟩ := atAngle_spectrum pd.posSemidef
  have rt : ∑ i, R i = 1 := by
    have e := congrArg (fun A : Sq I => A * (expo P x h)⁻¹) H.support
    have inv := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp pd.isUnit)
    simpa only [Matrix.mul_assoc,inv,Matrix.mul_one] using e
  let z : V → ℝ := fun i => log (v i)/h
  have ze : expo R z h = expo P x h := by
    have t (i : V) : exp (h*z i) = v i := by
      dsimp [z]
      rw [mul_div_cancel₀ _ hp.ne',exp_log (H.pos i)]
    simpa only [expo,binEval,t,Complex.coe_smul] using H.expand
  refine ⟨V,fv,R,z,⟨fun i => H.herm i,H.idem,H.orth,rt⟩,ze.symm,?_⟩
  intro s hs sh
  have rp (i : V) : 0 ≤ R i := (atAngle_proj_pos (H.herm i) (H.idem i)).nonneg
  have aff (a b : ℝ) :
      binEval R (fun i => a + b*exp (h*z i)) = binEval P (fun i => a + b*exp (h*x i)) := by
    rw [binEval_affine,binEval_affine,rt,pt]
    change _ + b • expo R z h = _ + b • expo P x h
    rw [ze]
  let D := 5*h*L^2
  have pos : expo R z s ≤ expo P (fun i => x i+D) s := by
    apply le_trans _ ((aff (1-s/h) (s/h)).le.trans _)
    · exact Finset.sum_le_sum fun i _ => smul_le_smul_of_nonneg_right
        (spectral_chord hs sh (z i)).1 (rp i)
    · exact Finset.sum_le_sum fun i _ => smul_le_smul_of_nonneg_right
        (single_chord (px i) hp lp small hs sh).1 (p i)
  have neg : expo P (fun i => x i+D) (-s) ≤ expo R z (-s) := by
    apply le_trans _ ((aff (1+s/h) (-(s/h))).ge.trans _)
    · exact Finset.sum_le_sum fun i _ => smul_le_smul_of_nonneg_right
        (single_chord (px i) hp lp small hs sh).2 (p i)
    · exact Finset.sum_le_sum fun i _ => smul_le_smul_of_nonneg_right
        (spectral_chord hs sh (z i)).2 (rp i)
  have cancel (u : ℝ) : exp (-u*D) • expo P (fun i => x i+D) u = expo P x u := by
    rw [← expo_shift]
    simp
  unfold WindowBridge.Both
  rw [expo_shift,expo_shift]
  exact ⟨(smul_le_smul_of_nonneg_left pos (exp_pos _).le).trans_eq (cancel s),
    (cancel (-s)).symm.le.trans (smul_le_smul_of_nonneg_left neg (exp_pos _).le)⟩

theorem tight_tensor (p : ∀ i, 0 ≤ P i) (src : TightControl P x h D) (n : ℕ) :
    TightControl (fun f : Fin n → U => jdInitialWord (fun j => P (f j)))
      (fun f => ∑ j, x (f j)) h (n*D) := by
  obtain ⟨V,fv,R,z,r,up,small⟩ := src
  have rp (i : V) : 0 ≤ R i := (atAngle_proj_pos (r.herm i) (r.idem i)).nonneg
  have lift {A B : Sq I} (ha : 0 ≤ A) (ab : A ≤ B) :
      tensorPowerMat A n ≤ tensorPowerMat B n :=
    Matrix.le_iff.mpr (indexOrder_tensor_mono ha.posSemidef (Matrix.le_iff.mp ab) n)
  refine ⟨Fin n → V,inferInstance,fun f => jdInitialWord (fun j => R (f j)),
    fun f => ∑ j, z (f j),projection_tensor r n,?_,?_⟩
  · rw [expo_tensor,expo_tensor,up]
  · intro s hs sl
    obtain ⟨l,u⟩ := small s hs sl
    have eq : (fun f : Fin n → V => (∑ j, z (f j))-n*D) =
        (fun f => ∑ j, (z (f j)-D)) := by
      funext f
      simp [Finset.sum_sub_distrib]
    unfold WindowBridge.Both
    rw [eq,expo_tensor,expo_tensor,expo_tensor R (fun i => z i-D),expo_tensor R (fun i => z i-D)]
    exact ⟨lift (expo_nonneg rp _ _) l,lift (expo_nonneg p _ _) u⟩

theorem tight_tensor_spectral (p : ∀ i, 0 ≤ P i) (src : TightControl P x h D) (n : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (R : V → Sq (Fin n → I)) (z : V → ℝ), ProjectionFamily R ∧
      tensorPowerMat (expo P x h) n = expo R z h ∧ ∀ s : ℝ, 0 < s → s < h →
        expo R (fun i => z i-n*D) s ≤ tensorPowerMat (expo P x s) n ∧
        tensorPowerMat (expo P x (-s)) n ≤ expo R (fun i => z i-n*D) (-s) := by
  obtain ⟨V,fv,R,z,r,eq,both⟩ := tight_tensor p src n
  rw [expo_tensor] at eq
  refine ⟨V,fv,R,z,r,eq,?_⟩
  intro s hs sl
  simpa only [WindowBridge.Both,expo_tensor] using both s hs sl

end RegularBridge
#print axioms RegularBridge.TightControl
#print axioms RegularBridge.TightControl.toSource
#print axioms RegularBridge.tight_single
#print axioms RegularBridge.tight_tensor
#print axioms RegularBridge.tight_tensor_spectral
