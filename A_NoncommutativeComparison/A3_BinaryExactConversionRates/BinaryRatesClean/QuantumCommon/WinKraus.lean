import QuantumCommon.WinKrausCount
import QuantumCommon.WinJointAuto

/-! Realizing the joint presentation using any Kraus family for the same
channel. The output scale depends only on the selected family size. -/

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m k p N : ℕ} {c : ℝ}

theorem winKraus_fixed_of_size (w : WinJoint X Y n m c) (hk : WinKrausSize w.Ψ k)
    (hs : 8*c ≤ 2^p) (hw : w.width N) :
    Nonempty (BinWitness X Y n m (p+N) (2^p * (k:ℝ))) := by
  obtain ⟨Φ,rfl,hΦ⟩ := hk
  obtain ⟨V,hv,hZ,hF⟩ := winPsi_kraus Φ w.isoL w.hB.1
  have hm : WinMoment
      (binEffects ((w.hA.1.1.eigenvectorUnitary : Sq w.H)ᴴ * w.J)) (winSpecQ w.hB.1 V)
      w.hA.1.1.eigenvalues w.hB.1.1.eigenvalues c := by
    intro s hl hu hn
    rw [hF, winPsiDual_eq hΦ]
    exact w.moments s hl hu hn
  obtain ⟨a,b,ha,hb,hx,hy,hi⟩ := winMoment_fixed p N
    (binEffects_psd _) (winSpecQ_psd w.hB.1 V)
    ((winGram w.hA.1 w.isoJ).trans (winSpecQ_sum w.hB.1 hv).symm)
    (fun i => ⟨w.hA.1.eigenvalues_pos i,binPadding_eigen_upper w.hA.1 w.hA.2 i⟩)
    (fun j => ⟨w.hB.1.eigenvalues_pos j,binPadding_eigen_upper w.hB.1 w.hB.2 j⟩)
    w.scale hm hw.1 hw.2 hs
  let E := Fin Φ.krausLen
  have he : (1:ℝ) ≤ (Φ.krausLen:ℝ) := by exact_mod_cast winKraus_pos Φ
  have hc : (1:ℝ) ≤ 2^p * (Φ.krausLen:ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) he
  refine ⟨⟨w.H,w.D,E,w.W,w.A,w.B,w.Z,((2^p:ℝ):ℂ) • (w.B ⊗ₖ (1 : Sq E)),w.J,V,
    ⟨w.hA.1.posSemidef,w.hA.2⟩,⟨w.hB.1.posSemidef,w.hB.2⟩,
    w.isoJ,hv,hc,w.pre,?_,?_,?_⟩⟩
  · rw [hZ,hΦ]
    exact w.post
  · rw [CPTPMap.apply_smul,binChannel_drop_tensor,trace_one,smul_smul,
      Complex.ofReal_mul,Complex.ofReal_natCast]
    simp only [E,Fintype.card_fin,sub_self]
    exact PosSemidef.zero
  · exact winSpec_env w.hA.1 w.hB.1 (by positivity : (0:ℝ) < 2^p)
      (by positivity : (0:ℝ) < ((2:ℝ)^p)⁻¹) ha hb hx hy hi

theorem winKraus_fixed (w : WinJoint X Y n m c) (hs : 8*c ≤ 2^p) (hw : w.width N) :
    Nonempty (BinWitness X Y n m (p+N) (2^p * (w.Ψ.krausLen:ℝ))) :=
  winKraus_fixed_of_size w ⟨w.Ψ,rfl,fun _ => rfl⟩ hs hw

theorem winKraus_of_size (w : WinJoint X Y n m c) (hk : WinKrausSize w.Ψ k) :
    ∃ p K : ℕ, (2:ℝ)^p < 16*c ∧ Nonempty (BinWitness X Y n m K (2^p * (k:ℝ))) := by
  obtain ⟨p,hp,hp'⟩ := winMoment_shift w.scale
  obtain ⟨N,hw⟩ := winJoint_width w
  exact ⟨p,p+N,hp',winKraus_fixed_of_size w hk hp hw⟩

theorem winKraus_auto (w : WinJoint X Y n m c) :
    ∃ p K : ℕ, (2:ℝ)^p < 16*c ∧ Nonempty (BinWitness X Y n m K (2^p * (w.Ψ.krausLen:ℝ))) :=
  winKraus_of_size w ⟨w.Ψ,rfl,fun _ => rfl⟩

theorem winKraus_min (w : WinJoint X Y n m c) :
    ∃ p K : ℕ, (2:ℝ)^p < 16*c ∧ Nonempty
      (BinWitness X Y n m K (2^p * ((min w.dim w.Ψ.krausLen:ℕ):ℝ))) := by
  rcases le_total w.dim w.Ψ.krausLen with h | h
  · simpa only [min_eq_left h] using winJoint_auto w
  · simpa only [min_eq_right h] using winKraus_auto w

theorem winKraus_best (w : WinJoint X Y n m c) :
    ∃ p K : ℕ, (2:ℝ)^p < 16*c ∧
      Nonempty (BinWitness X Y n m K (2^p * (winKrausCount w.Ψ:ℝ))) :=
  winKraus_of_size w (winKrausCount_least w.Ψ).1

end QuantumCommon
