import PinRevSpanDeviation
import SignedFloor

noncomputable section
namespace PinRev
open Matrix QCert QuantumCommon BlockDiagMemory WordFixed RegularBridge AnchorLift
open PinOrd CongruentForms Real Filter Topology
open scoped MatrixOrder ComplexOrder ComplexConjugate Kronecker
set_option maxHeartbeats 1900000
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ} {B : Sq D}
  {t δ ε H β s c : ℝ}

variable {Q : Sq (Fin n → D)}

theorem tilted_bound (hb : IsQuantumState B) (h : Compression n H β Q) (U : Rot D)
    (i : D) (z : ℝ) :
    let p := ((U.val * B * U.valᴴ) i i).re
    let S := tensorPowerMat (CFC.sqrt B) n
    let K := wordRep n U * Q * S
    Kᴴ * tensorPowerMat (tilt i p z) n * K ≤ exp ((-H+β)*n) • (1:Sq (Fin n → D)) := by
  intro p S K
  have e : K = tensorPowerMat (U.val * CFC.sqrt B) n * Q := by
    rw [show K = wordRep n U * Q * S from rfl,Matrix.mul_assoc,(h.inv (CFC.sqrt B)).eq,
      ← Matrix.mul_assoc,wordRep,tensorPowerMat_mul]
  rw [e,conjTranspose_mul,h.herm.eq,Matrix.mul_assoc Q _ (tensorPowerMat _ _),
    ← Matrix.mul_assoc _ (tensorPowerMat (U.val * CFC.sqrt B) n) Q,
    Matrix.mul_assoc Q,tensorPowerMat_conjTranspose,tensorPowerMat_mul,tensorPowerMat_mul]
  exact h.bound _ (tilted_state hb U i z)

theorem outside_bound (hb : IsQuantumState B) (h : Compression n H β Q)
    (ht : 0 < t) (hu : t ≤ 1) (hd : 2*t ≤ δ) (U : Rot D) (i : D) :
    let p := ((U.val * B * U.valᴴ) i i).re
    let L := outside i p δ n * wordRep n U * Q
    L * tensorPowerMat B n * Lᴴ ≤
      exp (log 2 + (-H+β-t^2)*n) • (1:Sq (Fin n → D)) := by
  intro p L
  let S := tensorPowerMat (CFC.sqrt B) n
  let K := wordRep n U * Q * S
  let D₀ := outside i p δ n
  have e : L * S = D₀ * K := by
    simp only [L,D₀,K,Matrix.mul_assoc]
  have pr : Projector D₀ := outside_proj _ _ _ _
  obtain ⟨hp,hl⟩ := diag_unit (rotated_state hb U) i
  have bound : Kᴴ * D₀ * K ≤ exp (log 2 + (-H+β-t^2)*n) • (1:Sq (Fin n → D)) := by
    have a := (Matrix.le_iff.mp (deviation_diag hp hl ht hu hd i n)).conjTranspose_mul_mul_same K
    rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.le_iff,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_add,Matrix.add_mul] at a
    have b := (tilted_bound hb h U i t)
    have d := (tilted_bound hb h U i (-t))
    have g := a.trans (smul_le_smul_of_nonneg_left (add_le_add b d) (exp_pos _).le)
    rw [← add_smul,smul_smul,← two_mul] at g
    rw [show log 2 + (-H+β-t^2)*n = -(t^2)*n + (log 2 + (-H+β)*n) by ring,
      Real.exp_add,Real.exp_add,exp_log (by norm_num : (0:ℝ)<2)]
    exact g
  have k : (L * S)ᴴ * ((L * S)ᴴ)ᴴ ≤ exp (log 2 + (-H+β-t^2)*n) • (1:Sq (Fin n → D)) := by
    rw [conjTranspose_conjTranspose,e,conjTranspose_mul,pr.hermitian.eq,Matrix.mul_assoc,
      ← Matrix.mul_assoc D₀,pr.square,← Matrix.mul_assoc]
    exact bound
  have s := RayForms.gram_swap (exp_pos _).le k
  have sq : S * Sᴴ = tensorPowerMat B n := by
    rw [show S = tensorPowerMat (CFC.sqrt B) n from rfl,tensorPowerMat_conjTranspose,form_root_self,
      tensorPowerMat_mul,CFC.sqrt_mul_sqrt_self _ hb.1.nonneg]
  rwa [conjTranspose_conjTranspose,conjTranspose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc L S Sᴴ,sq] at s

theorem outer_le {A V : Sq D} (p : Projector A) (q : Projector V) :
    V * A * V ≤ 1 := by
  have k := (Matrix.le_iff.mp p.bound).mul_mul_conjTranspose_same V
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,q.hermitian.eq,q.square,← Matrix.le_iff] at k
  exact k.trans q.bound

theorem outer_contract (h : Compression n H β Q) (U : Rot D) {A : Sq (Fin n → D)}
    (p : Projector A) : A * wordRep n U * Q * (A * wordRep n U * Q)ᴴ ≤ 1 := by
  let W := wordRep n U
  have j : Commute Q W := h.inv U.val
  have q : Projector Q := ⟨h.herm,h.idem⟩
  change A * W * Q * (A * W * Q)ᴴ ≤ _
  rw [conjTranspose_mul,conjTranspose_mul,p.hermitian.eq,q.hermitian.eq,Matrix.mul_assoc _ Q,
    ← Matrix.mul_assoc Q Q,q.square,← Matrix.mul_assoc,Matrix.mul_assoc A W,j.symm.eq,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ W Wᴴ,word_coiso,Matrix.mul_one]
  exact outer_le q p

end PinRev
#print axioms PinRev.tilted_bound
#print axioms PinRev.outside_bound
#print axioms PinRev.outer_le
#print axioms PinRev.outer_contract