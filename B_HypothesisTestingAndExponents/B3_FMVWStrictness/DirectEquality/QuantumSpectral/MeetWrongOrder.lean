import QuantumSpectral.MeetCapLower
import QuantumSpectral.MeetRates

/-! Intersecting with the common support before taking the individual
polynomial hulls loses points, even for the rank-two example. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder

def shortRaw : Set (Space 4) :=
  (singleSet (Real.exp shortR • shortP) ∪ singleSet (Real.exp shortR • shortQ)) ∩
    {X | shortJ * X = X}

theorem meet_hull_unit {d : ℕ} {S : Set (Space d)} {X : Space d}
    (hs : ∀ Y ∈ S, sq Y ≤ 1) (hx : X ∈ hull S) : sq X ≤ 1 := by
  let f := fun Y : Space d => (Xᴴ * Y).trace
  have fp : Poly f := by
    simp only [f,Matrix.trace,diag_apply,Matrix.mul_apply]
    apply poly_sum
    intro i
    apply poly_sum
    intro j
    exact (Poly.const _).mul (Poly.entry j i)
  have le : sq X ≤ Real.sqrt (sq X) := by
    apply le_trans (Complex.re_le_norm _)
    apply hx f fp
    intro Y hy
    refine (sq_cauchy X Y).trans ?_
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _)
      ((Real.sqrt_le_sqrt (hs Y hy)).trans_eq Real.sqrt_one)
  by_contra! gt
  have t := (sq_le_sq₀ (zero_le_one.trans gt.le) (Real.sqrt_nonneg _)).mpr le
  rw [Real.sq_sqrt (zero_le_one.trans gt.le)] at t
  nlinarith

private theorem raw_bound {P X : Space 4} (pp : P.PosSemidef) (k : shortA*P=shortCommon)
    (jx : shortJ * X = X) (hx : X ∈ singleSet (Real.exp shortR • P)) : sq X ≤ 1 := by
  unfold singleSet at hx
  rw [single_gram_balls (pp.smul (Real.exp_pos _).le)] at hx
  rcases hx with s|s
  · exact s
  have jg : shortJ * (X*Xᴴ) = X*Xᴴ := by rw [← Matrix.mul_assoc,jx]
  have u := short_conjugate (A := shortA) (show X*Xᴴ ≤ Real.exp shortR • P from s)
  rw [shortA_fixed (posSemidef_self_mul_conjTranspose X) jg,
    Matrix.mul_smul,Matrix.smul_mul,(shortA_compress pp k).1] at u
  have e : Real.exp shortR • shortCommon = shortRho := by
    rw [shortCommon,smul_smul,shortR,Real.exp_log (by norm_num),shortRho]
    norm_num
  rw [e] at u
  exact (sq_le_of_gram u).trans_eq (by rw [shortRho_flat.2,Complex.one_re])

theorem shortRaw_hull {X : Space 4} (hx : X ∈ hull shortRaw) : sq X ≤ 1 := by
  apply meet_hull_unit _ hx
  rintro Y ⟨l|l,j⟩
  · exact raw_bound shortP_flat.1 shortA_P j l
  · exact raw_bound shortQ_flat.1 shortA_Q j l

theorem short_wrong_order :
    ∃ X ∈ hull (singleSet (Real.exp shortR • shortP) ∪ singleSet (Real.exp shortR • shortQ)),
      shortJ * X = X ∧ X ∉ hull shortRaw := by
  let c := shortCap shortR (1/2)
  have big : 1/2 < c := by
    have t := shortX_gt (h := 1/2) (by norm_num) (by norm_num)
    unfold c shortCap
    rw [sub_self,mul_zero,Real.exp_zero,one_mul,Real.lt_sqrt (by norm_num)]
    linarith
  have l : c • shortJ ∈ bareRegion (augmentedTests {shortP,shortQ} shortR) :=
    short_lower shortR (h:=1/2) (by constructor <;> norm_num)
  obtain ⟨X,eq⟩ := gram_root l.1
  have pt := meet_positive shortP_flat.1 shortQ_flat.1
  have hx : X ∈ hull (gramSet (augmentedTests {shortP,shortQ} shortR)) := by
    apply (gram_hull ⟨shortRho,Or.inl shortRho_flat⟩ (Positive.augmented_compact shortRho_flat pt shortR)
      (fun A ha => Positive.augmented_pos pt shortR ⟨A,ha⟩)).mpr
    rw [eq]
    exact l.2
  rw [augmentedTests,image_insert_eq,image_singleton,two_gram_eq] at hx
  refine ⟨X,hx,?_,?_⟩
  · have a := meet_fixed l.1 eq.le
    have id : shortJ * supportProj (c • shortJ) = supportProj (c • shortJ) := by
      have s : shortJ * (c • shortJ) = c • shortJ := by rw [Matrix.mul_smul,shortJ_idem]
      have e := congrArg (fun A => A * matPosRpow (c • shortJ) (-1)) s
      rw [Matrix.mul_assoc] at e
      have v : (c • shortJ) * matPosRpow (c • shortJ) (-1) = supportProj (c • shortJ) := by
        conv_lhs => lhs; rw [← matPosRpow_one_eq_self (moment_isPSD l.1)]
        rw [matPosRpow_mul_matPosRpow l.1.isHermitian, add_neg_cancel]
        rfl
      rwa [v] at e
    rw [← a,← Matrix.mul_assoc,id]
  · intro bad
    have u := shortRaw_hull bad
    rw [sq,Matrix.trace_mul_comm,eq,shortJ_diag,shortDiag_smul,shortDiag_trace] at u
    linarith

end QuantumSpectral

#print axioms QuantumSpectral.shortRaw
#print axioms QuantumSpectral.meet_hull_unit
#print axioms QuantumSpectral.shortRaw_hull
#print axioms QuantumSpectral.short_wrong_order
