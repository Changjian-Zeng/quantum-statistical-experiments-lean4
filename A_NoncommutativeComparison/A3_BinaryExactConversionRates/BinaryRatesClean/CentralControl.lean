import ExactControl
import SpectralPull
noncomputable section
namespace RegularBridge
open WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 3000000

variable {I F D U V : Type} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
    [Fintype D] [Fintype U] [Fintype V] {P : U → Sq I} {x : U → ℝ} {Q : V → Sq F}
    {y : V → ℝ} {h L d : ℝ} {N : ℕ}

def pullSum (W : D → Matrix I F ℂ) (b : D → ℝ) (s : ℝ) (M : Sq I) : Sq F :=
  ∑ j, exp (s*b j) • ((W j)ᴴ * M * W j)

omit [DecidableEq F] [DecidableEq I] in
theorem pull_mono (W : D → Matrix I F ℂ) (b : D → ℝ) (s : ℝ) :
    Monotone (pullSum W b s) := by
  intro M K mk
  apply Finset.sum_le_sum
  intro j _
  apply smul_le_smul_of_nonneg_left _ (exp_pos _).le
  have e := (Matrix.le_iff.mp mk).conjTranspose_mul_mul_same (W j)
  rw [Matrix.mul_sub,Matrix.sub_mul] at e
  exact Matrix.le_iff.mpr e

omit [DecidableEq F] [DecidableEq I] [Fintype F] in
theorem pull_scale (W : D → Matrix I F ℂ) (b : D → ℝ) (s c : ℝ) (M : Sq I) :
    pullSum W b s (c • M) = c • pullSum W b s M := by
  rw [pullSum,pullSum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_smul,Matrix.smul_mul,smul_comm]

omit [DecidableEq I] in
theorem pull_eval {W : D → Matrix I F ℂ} {b : D → ℝ} (hw : ∑ j, (W j)ᴴ * W j = 1)
    {A : Sq F} {B : Sq I} {s : ℝ} (he : ∀ j, W j * A = exp (s*b j) • (B * W j)) :
    A = pullSum W b s B := by
  calc
    A = (∑ j, (W j)ᴴ * W j)*A := by rw [hw,Matrix.one_mul]
    _ = _ := by
      rw [Matrix.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by
        rw [Matrix.mul_assoc,he,Matrix.mul_smul,Matrix.mul_assoc]

theorem central_control (q : ∀ i, 0 ≤ Q i) (qt : ∑ i, Q i = 1) (qy : ∀ i, 0 ≤ y i)
    (hp : 0 < h) (src : TightControl P x h d)
    {W : D → Matrix I F ℂ} {b : D → ℝ} (hw : ∑ j, (W j)ᴴ * W j = 1)
    (inter : ∀ j s, W j * expo Q y s = exp (s*b j) • (expo P x s * W j)) :
    TightControl Q y h d := by
  obtain ⟨A,fa,T,u,t,eq,small⟩ := src
  have bot : (1:Sq F) ≤ expo Q y h := by
    rw [← qt]
    exact Finset.sum_le_sum fun i _ => (one_smul ℝ (Q i)).symm.le.trans
      (smul_le_smul_of_nonneg_right (one_le_exp_iff.mpr (mul_nonneg hp.le (qy i))) (q i))
  have pd : (expo Q y h).PosDef := by
    simpa using Matrix.PosDef.one.add_posSemidef (Matrix.le_iff.mp bot)
  obtain ⟨Z,fz,v,R,H⟩ := atAngle_spectrum pd.posSemidef
  have rt : ∑ i, R i = 1 := by
    have e := congrArg (fun A : Sq F => A * (expo Q y h)⁻¹) H.support
    have inv := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp pd.isUnit)
    simpa only [Matrix.mul_assoc,inv,Matrix.mul_one] using e
  let z : Z → ℝ := fun i => log (v i)/h
  have ze : expo R z h = expo Q y h := by
    have e (i : Z) : exp (h*z i) = v i := by
      dsimp [z]
      rw [mul_div_cancel₀ _ hp.ne',exp_log (H.pos i)]
    simpa only [expo,binEval,e,Complex.coe_smul] using H.expand
  have r : ProjectionFamily R := ⟨fun i => H.herm i,H.idem,H.orth,rt⟩
  have e (j : D) : W j * expo R z h = exp (h*b j) • (expo T u h * W j) := by
    rw [ze,← eq,inter]
  have lift (s : ℝ) : expo R (fun i => z i-d) s =
      pullSum W b s (expo T (fun i => u i-d) s) := by
    rw [expo_shift,expo_shift,pull_scale,spectral_pull_sum t r hp hw e]
    rfl
  have raw (s : ℝ) : expo Q y s = pullSum W b s (expo P x s) :=
    pull_eval hw (fun j => inter j s)
  refine ⟨Z,fz,R,z,r,ze.symm,?_⟩
  intro s sp sl
  unfold WindowBridge.Both
  rw [lift,lift,raw,raw]
  exact ⟨pull_mono W b s (small s sp sl).1,pull_mono W b (-s) (small s sp sl).2⟩

def RegularSource (Q : V → Sq F) (y : V → ℝ) (N : ℕ) (L : ℝ) : Prop :=
  ∃ (I U D : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype U) (_ : Fintype D)
    (P : U → Sq I) (x : U → ℝ) (W : D → Matrix (Fin N → I) F ℂ) (b : D → ℝ),
    (∀ i, 0 ≤ P i) ∧ (∑ i, P i = 1) ∧ (∀ i, x i ∈ Set.Icc 0 L) ∧
    (∑ j, (W j)ᴴ * W j = 1) ∧
    ∀ j s, W j * expo Q y s = exp (s*b j) • (tensorPowerMat (expo P x s) N * W j)

theorem regular_control (q : ∀ i, 0 ≤ Q i) (qt : ∑ i, Q i = 1) (qy : ∀ i, 0 ≤ y i)
    (hp : 0 < h) (lp : 0 ≤ L) (hl : h*L ≤ 1/5) (loss : N*(5*h*L^2) ≤ d)
    (src : RegularSource Q y N L) : SourceControl Q y h d := by
  obtain ⟨B,M,J,fb,db,fm,fj,E,u,W,b,p,pt,px,hw,inter⟩ := src
  have tc := tight_tensor p (tight_single p pt px hp lp hl) N
  apply source_control_mono _ loss
  exact (central_control q qt qy hp tc (W := W) (b := b) hw
    (fun j s => by rw [expo_tensor]; exact inter j s)).toSource

end RegularBridge
#print axioms RegularBridge.pullSum
#print axioms RegularBridge.pull_mono
#print axioms RegularBridge.pull_scale
#print axioms RegularBridge.pull_eval
#print axioms RegularBridge.central_control
#print axioms RegularBridge.RegularSource
#print axioms RegularBridge.regular_control
