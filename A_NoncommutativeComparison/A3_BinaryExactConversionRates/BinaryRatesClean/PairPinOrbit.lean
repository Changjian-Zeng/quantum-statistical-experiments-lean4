import PositiveTest
import PinnedPairRing

noncomputable section
namespace PinnedRates.Faithful
open Matrix QuantumCommon QCert BlockDiagMemory JointLift Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
set_option maxHeartbeats 1750000

variable {D O F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype O] [DecidableEq O] {X : Sq D} {Y : Sq O} {W : Sq F}
  {Φ : CPTPMap (D ⊕ F) (O ⊕ F)}

theorem cp_mono (R : CPMap D F) {A B : Sq D} (h : A ≤ B) :
    R.apply A ≤ R.apply B := by
  have e : R.apply (B - A) = R.apply B - R.apply A :=
    map_sub R.toLinearMap B A
  have p := R.apply_posSemidef (Matrix.le_iff.mp h)
  rw [e] at p
  exact Matrix.le_iff.mpr p

theorem cp_diagonal (I : Type) [Fintype I] [DecidableEq I] (T : CPMap D F) (A : Sq D) :
    (liftCP I T).apply ((1:Sq I) ⊗ₖ A) = (1:Sq I) ⊗ₖ T.apply A := by
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  rw [liftCP_apply,kronecker_apply]
  have e : ((1:Sq I) ⊗ₖ A).submatrix (Prod.mk i) (Prod.mk j) = (1:Sq I) i j • A := rfl
  rw [e]
  exact congrArg (fun M : Sq F => M a b) (map_smul T.toLinearMap ((1:Sq I) i j) A)

theorem cp_upper (p : X.PosDef) (q : W.PosSemidef)
    (e : W = (splitR Φ).apply X + (splitV Φ).apply W) :
    ∃ H : Sq (D × F), H.PosSemidef ∧
      (liftCP D (splitR Φ)).apply (twin D) + (liftCP D (splitV Φ)).apply H ≤ H := by
  have pd : ((1 : Sq D) ⊗ₖ X).PosDef := JointGrid.positive_kron Matrix.PosDef.one p
  have ran : LinearMap.range ((1:Sq D) ⊗ₖ X).mulVecLin = ⊤ := LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr pd.isUnit)
  obtain ⟨c,hc,le⟩ := calib_dominated twin_pos pd.posSemidef (by rw [ran]; exact le_top)
  let M := (1:Sq D) ⊗ₖ W
  have hm : M.PosSemidef := Matrix.PosSemidef.one.kronecker q
  refine ⟨(c:ℂ) • M,hm.smul (Complex.nonneg_iff.mpr ⟨hc,rfl⟩),?_⟩
  apply le_trans (add_le_add_left (cp_mono (liftCP D (splitR Φ)) le) _)
  have act (T : CPMap D F) (A : Sq D) :
      (liftCP D T).apply ((c:ℂ) • ((1:Sq D) ⊗ₖ A)) = (c:ℂ) • ((1:Sq D) ⊗ₖ T.apply A) := by
    rw [← cp_diagonal]
    exact map_smul (liftCP D T).toLinearMap _ _
  have av : (liftCP D (splitV Φ)).apply ((c:ℂ) • M) =
      (c:ℂ) • ((1:Sq D) ⊗ₖ (splitV Φ).apply W) := by
    rw [← cp_diagonal]
    exact map_smul (liftCP D (splitV Φ)).toLinearMap _ _
  rw [act,av, ← smul_add, ← Matrix.kronecker_add, ← e]

theorem cp_solution (p : X.PosDef) (q : W.PosSemidef)
    (e : W = (splitR Φ).apply X + (splitV Φ).apply W) :
    ∃ T : CPMap D F, Solves Φ T := by
  obtain ⟨H,hp,ub⟩ := cp_upper p q e
  let R := (liftCP D (splitR Φ)).apply (twin D)
  let V := (liftCP D (splitV Φ)).toLinearMap
  let Z : ℕ → Sq (D × F) := Nat.rec 0 (fun _ z => R + V z)
  have h0 : Z 0 = 0 := rfl
  have step (n : ℕ) : Z (n+1) = R + V (Z n) := rfl
  have hr : R.PosSemidef := (liftCP D (splitR Φ)).apply_posSemidef twin_pos
  have hv (M) (hm : M.PosSemidef) : (V M).PosSemidef :=
    (liftCP D (splitV Φ)).apply_posSemidef hm
  have bounds (n : ℕ) : (Z n).PosSemidef ∧ Z n ≤ H := by
    induction n with
    | zero => rw [h0]; exact ⟨Matrix.PosSemidef.zero,hp.nonneg⟩
    | succ n ih =>
      rw [step]
      exact ⟨hr.add (hv _ ih.1),(add_le_add_right (cp_mono _ ih.2) R).trans ub⟩
  have lim : Tendsto (fun n => (Z n).trace.re / (n:ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => div_nonneg (Complex.nonneg_iff.mp (bounds n).1.trace_nonneg).1
      (Nat.cast_nonneg n)) ?_ ((tendsto_const_nhds (x:=H.trace.re)).div_atTop tendsto_natCast_atTop_atTop)
    intro n
    have u := (Complex.nonneg_iff.mp (Matrix.le_iff.mp (bounds n).2).trace_nonneg).1
    rw [trace_sub,Complex.sub_re] at u
    exact div_le_div_of_nonneg_right (sub_nonneg.mp u) (Nat.cast_nonneg n)
  obtain ⟨A,ha,eq⟩ := positive_fixed hr hv (split_contraction D Φ) h0 step lim
  exact map_of_matrix Φ ha eq

end PinnedRates.Faithful
#print axioms PinnedRates.Faithful.cp_mono
#print axioms PinnedRates.Faithful.cp_diagonal
#print axioms PinnedRates.Faithful.cp_upper
#print axioms PinnedRates.Faithful.cp_solution