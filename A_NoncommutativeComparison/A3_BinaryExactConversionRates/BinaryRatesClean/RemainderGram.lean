import ReadingConclusion
import PositiveOrder

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge JointGrid JointLift WindowBridge SingleSign
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 2400000

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {s : ℝ} {A X : Sq D} {T : Sq (I × D)}

theorem power_of_gauge (ha : A.PosSemidef) (hu : s < 1) :
    powSum s A = gauge s A ^ ((1-s)⁻¹) := by
  have hp := inv_pos.mpr (sub_pos.mpr hu)
  change powSum s A = (powSum s A ^ ((1:ℝ)/((1-s)⁻¹))) ^ ((1-s)⁻¹)
  rw [← rpow_mul (powSum_nonneg ha s),one_div,inv_mul_cancel₀ hp.ne',rpow_one]

theorem power_gram (B : Sq D) (hu : s < 1) :
    powSum s (B * Bᴴ) = powSum s (Bᴴ * B) := by
  rw [power_of_gauge (Matrix.posSemidef_self_mul_conjTranspose B) hu,
    power_of_gauge (Matrix.posSemidef_conjTranspose_mul_self B) hu,gauge_gram hu]

theorem statistic_right (A : Sq D) (hu : s < 1) (ht : T.PosSemidef) :
    statistic s A T = powSum s ((CFC.sqrt T)ᴴ * ((1:Sq I) ⊗ₖ (Aᴴ*A)) * CFC.sqrt T) := by
  let W := (1:Sq I) ⊗ₖ A
  have e : W * T * Wᴴ = (W * CFC.sqrt T) * (W * CFC.sqrt T)ᴴ := by
    rw [conjTranspose_mul,(CFC.sqrt_nonneg T).posSemidef.isHermitian.eq,
      Matrix.mul_assoc W (CFC.sqrt T),← Matrix.mul_assoc (CFC.sqrt T),CFC.sqrt_mul_sqrt_self T ht.nonneg]
    exact Matrix.mul_assoc _ _ _
  have g : Wᴴ * W = (1:Sq I) ⊗ₖ (Aᴴ*A) := by
    simp only [W,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,Matrix.one_mul]
  rw [statistic,e,power_gram _ hu,conjTranspose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc _ Wᴴ,g]

theorem statistic_gram (h : Aᴴ*A = Xᴴ*X) (hu : s < 1) (ht : T.PosSemidef) :
    statistic s A T = statistic s X T := by
  rw [statistic_right A hu ht,statistic_right X hu ht,h]

theorem power_mono (ha : A.PosSemidef) (hb : X.PosSemidef) (h : A ≤ X) (hu : s < 1) :
    powSum s A ≤ powSum s X := by
  rcases lt_trichotomy 0 s with hp|hz|hn
  · rw [power_of_gauge ha hu,power_of_gauge hb hu]
    exact rpow_le_rpow (gauge_nonneg ha _) (positive_mono hp hu ha hb h)
      (inv_pos.mpr (sub_pos.mpr hu)).le
  · subst s
    have ev {M : Sq D} (hm : M.PosSemidef) : powSum 0 M = M.trace.re := by
      obtain ⟨P,x,p,_,hx,e⟩ := unit_spectrum hm
      rw [powSum,← e,mass_eval p hx]
      simp only [sub_zero,inv_one,rpow_one]
    rw [ev ha,ev hb]
    have k := (Complex.nonneg_iff.mp (Matrix.le_iff.mp h).trace_nonneg).1
    rwa [Matrix.trace_sub,Complex.sub_re,sub_nonneg] at k
  · rw [power_of_gauge ha hu,power_of_gauge hb hu]
    exact rpow_le_rpow (gauge_nonneg ha _) (negative_mono hn ha hb h)
      (inv_pos.mpr (sub_pos.mpr hu)).le

theorem statistic_le_gram {B : Sq D} (h : Aᴴ*A ≤ Bᴴ*B) (hu : s < 1) (ht : T.PosSemidef) :
    statistic s A T ≤ statistic s B T := by
  rw [statistic_right A hu ht,statistic_right B hu ht]
  have p : (1:Sq I).PosSemidef := Matrix.PosSemidef.one
  apply power_mono ((p.kronecker (Matrix.posSemidef_conjTranspose_mul_self A)).conjTranspose_mul_mul_same _)
    ((p.kronecker (Matrix.posSemidef_conjTranspose_mul_self B)).conjTranspose_mul_mul_same _) _ hu
  have k (U V : Sq D) : (1:Sq I) ⊗ₖ (U-V) = (1:Sq I) ⊗ₖ U - (1:Sq I) ⊗ₖ V := by
    ext ⟨i,j⟩ ⟨u,v⟩ : 1
    simp only [kronecker_apply,Matrix.sub_apply,mul_sub]
  rw [Matrix.le_iff,← Matrix.sub_mul,← Matrix.mul_sub,← k]
  exact (p.kronecker (Matrix.le_iff.mp h)).conjTranspose_mul_mul_same _

theorem statistic_bound (hx : X.PosDef) (hs : 0 < s) (hu : s < 1) (L : Sq D) :
    ∃ c : ℝ, 0 < c ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (T : Sq (I × D)),
      T.PosSemidef → statistic s L T ≤ c * statistic s X T := by
  let K : Sq D := L * ↑(hx.isUnit.unit⁻¹)
  have e : K * X = L := by
    rw [show K = L * ↑(hx.isUnit.unit⁻¹) from rfl,Matrix.mul_assoc,
      show (↑(hx.isUnit.unit⁻¹) : Sq D) * X = 1 from hx.isUnit.unit.inv_mul,Matrix.mul_one]
  obtain ⟨c,hc,k⟩ := amp_dominate K
  refine ⟨c ^ ((1-s)⁻¹),rpow_pos_of_pos hc _,?_⟩
  intro J fj dj U hU
  let B := (1:Sq J) ⊗ₖ X
  let V := (1:Sq J) ⊗ₖ K
  have p := hU.mul_mul_conjTranspose_same B
  have q := p.mul_mul_conjTranspose_same V
  have eq : ((1:Sq J) ⊗ₖ L) * U * ((1:Sq J) ⊗ₖ L)ᴴ = V * (B*U*Bᴴ) * Vᴴ := by
    have f : V * B = (1:Sq J) ⊗ₖ L := by
      simp only [V,B,← mul_kronecker_mul,Matrix.one_mul,e]
    rw [← f,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [statistic,statistic,eq,power_of_gauge q hu,power_of_gauge p hu,
    ← mul_rpow hc.le (gauge_nonneg p s)]
  exact rpow_le_rpow (gauge_nonneg q s) (positive_sandwich hs hu p hc.le (k J))
    (inv_pos.mpr (sub_pos.mpr hu)).le

end CongruentForms
#print axioms CongruentForms.power_of_gauge
#print axioms CongruentForms.power_gram
#print axioms CongruentForms.statistic_right
#print axioms CongruentForms.statistic_gram
#print axioms CongruentForms.power_mono
#print axioms CongruentForms.statistic_le_gram
#print axioms CongruentForms.statistic_bound
