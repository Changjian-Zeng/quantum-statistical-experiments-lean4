import QuantumCommon.WinPsi
import QuantumCommon.WinMomentBound
import QuantumCommon.WinTransfer

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}


def winPower {H W : Type} [Fintype H] [DecidableEq H] {A : Sq H}
    (ha : A.PosDef) (J : Matrix H W ℂ) (s : ℝ) : Sq W :=
  binEval (binEffects ((ha.1.eigenvectorUnitary : Sq H)ᴴ * J))
    (fun i => ha.1.eigenvalues i ^ (-s))

/-- The input supplies one channel between the anchor spaces. The two
    coordinate changes do not have the type of a source-to-target channel. -/
structure WinJoint (X : Fin 2 → Sq I) (Y : Fin 2 → Sq G) (n m : ℕ) (c : ℝ) where
  H : Type
  D : Type
  W : Type
  F : Type
  [fh : Fintype H]
  [fd : Fintype D]
  [fw : Fintype W]
  [ff : Fintype F]
  [dh : DecidableEq H]
  [dd : DecidableEq D]
  [dw : DecidableEq W]
  [df : DecidableEq F]
  [nw : Nonempty W]
  [nf : Nonempty F]
  A : Sq H
  B : Sq D
  Z : Sq W
  J : Matrix H W ℂ
  L : Matrix D F ℂ
  Ψ : CPTPMap W F
  hA : State A
  hB : State B
  isoJ : Jᴴ * J = 1
  isoL : Lᴴ * L = 1
  scale : 1 ≤ c
  pre : Exact (fun i => tensorPowerMat (X i) n) ![A,J * Z * Jᴴ]
  post : Exact ![B,L * Ψ.apply Z * Lᴴ] (fun i => tensorPowerMat (Y i) m)
  moments : ∀ s : ℝ, -1 ≤ s → s ≤ 1 → s ≠ 0 →
    (s⁻¹ • (winPower hA.1 J s - (c^(-s)) • meanDualApply Ψ (winPower hB.1 L s))).PosSemidef

attribute [instance] WinJoint.fh WinJoint.fd WinJoint.fw WinJoint.ff
  WinJoint.dh WinJoint.dd WinJoint.dw WinJoint.df WinJoint.nw WinJoint.nf

def WinJoint.dim (w : WinJoint X Y n m c) : ℕ := Fintype.card (w.W × w.F)

def WinJoint.width (w : WinJoint X Y n m c) (N : ℕ) : Prop :=
  (∀ i, (w.hA.1.1.eigenvalues i)⁻¹ ≤ (2:ℝ)^N) ∧
  (∀ j, (w.hB.1.1.eigenvalues j)⁻¹ ≤ (2:ℝ)^N)

theorem winJoint_fixed (w : WinJoint X Y n m c) {p N : ℕ}
    (hs : 8*c ≤ 2^p) (hw : w.width N) :
    Nonempty (BinWitness X Y n m (p+N) (2^p * (w.dim:ℝ))) := by
  obtain ⟨V,hv,hZ,hF⟩ := winPsi w.Ψ w.isoL w.hB.1
  have hm : WinMoment
      (binEffects ((w.hA.1.1.eigenvectorUnitary : Sq w.H)ᴴ * w.J)) (winSpecQ w.hB.1 V)
      w.hA.1.1.eigenvalues w.hB.1.1.eigenvalues c := by
    intro s hl hu hn
    rw [hF]
    exact w.moments s hl hu hn
  obtain ⟨a,b,ha,hb,hx,hy,hi⟩ := winMoment_fixed p N
    (binEffects_psd _) (winSpecQ_psd w.hB.1 V)
    ((winGram w.hA.1 w.isoJ).trans (winSpecQ_sum w.hB.1 hv).symm)
    (fun i => ⟨w.hA.1.eigenvalues_pos i,binPadding_eigen_upper w.hA.1 w.hA.2 i⟩)
    (fun j => ⟨w.hB.1.eigenvalues_pos j,binPadding_eigen_upper w.hB.1 w.hB.2 j⟩)
    w.scale hm hw.1 hw.2 hs
  let E := Fin (Fintype.card (w.W × w.F))
  have he : (1:ℝ) ≤ (w.dim:ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := w.W × w.F))
  have hc : (1:ℝ) ≤ 2^p * (w.dim:ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) he
  refine ⟨⟨w.H,w.D,E,w.W,w.A,w.B,w.Z,((2^p:ℝ):ℂ) • (w.B ⊗ₖ (1 : Sq E)),w.J,V,
    ⟨w.hA.1.posSemidef,w.hA.2⟩,⟨w.hB.1.posSemidef,w.hB.2⟩,
    w.isoJ,hv,hc,w.pre,?_,?_,?_⟩⟩
  · rw [hZ]
    exact w.post
  · rw [CPTPMap.apply_smul,binChannel_drop_tensor,trace_one,smul_smul,
      Complex.ofReal_mul,Complex.ofReal_natCast]
    simp only [E,WinJoint.dim,Fintype.card_fin,sub_self]
    exact PosSemidef.zero
  · exact winSpec_env w.hA.1 w.hB.1 (by positivity : (0:ℝ) < 2^p)
      (by positivity : (0:ℝ) < ((2:ℝ)^p)⁻¹) ha hb hx hy hi
end QuantumCommon
