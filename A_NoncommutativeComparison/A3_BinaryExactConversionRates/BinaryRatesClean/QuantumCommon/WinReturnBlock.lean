import QuantumCommon.WinAuxiliary
import QuantumCommon.WinPairStart
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}

theorem winReturn_marginal {H D E W : Type} [Fintype H] [Fintype D] [Fintype E] [Fintype W]
    [DecidableEq H] [DecidableEq D] [DecidableEq E] [DecidableEq W]
    {A : Sq H} {B : Sq D} {J : Matrix H W ℂ} {V : Matrix (D × E) W ℂ} {R : Sq (D × E)}
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hc : 1 ≤ c)
    (hj : Jᴴ*J = 1) (hv : Vᴴ*V = 1)
    (hm : ((c:ℂ) • B - (binChannel_drop D E).apply R).PosSemidef)
    (hi : BinScreen A R J V K) (hk : K ≤ 10) :
    ∃ T : CPTPMap (H × Fin 2) (D × Fin 2),
      (∀ Z : Sq W, T.apply ((J * Z * Jᴴ) ⊗ₖ winAux 1) =
        (CPTPMap.ofIsometry V hv).apply Z ⊗ₖ winAux 1) ∧
      LoewnerLE (T.apply (A ⊗ₖ winAux 0)) ((c:ℂ) • (B ⊗ₖ winAux 0)) := by
  let U := kronChannel (binChannel_drop D E) (CPTPMap.id (Fin 2))
  obtain ⟨P,he,hc',hd⟩ := winAux_contract hj hv hi hk
  have hp := U.apply_posSemidef hd
  rw [CPTPMap.apply_sub] at hp
  have hm' : ((c:ℂ) • (B ⊗ₖ realDiag winD) - U.apply (R ⊗ₖ realDiag winD)).PosSemidef := by
    have h : IsQuantumState (realDiag winD) := winAux_states 0
    rw [show U = kronChannel (binChannel_drop D E) (CPTPMap.id (Fin 2)) from rfl,
      kron_apply,CPTPMap.id_apply]
    have eq : (c:ℂ) • (B ⊗ₖ realDiag winD) -
        (binChannel_drop D E).apply R ⊗ₖ realDiag winD =
        ((c:ℂ) • B - (binChannel_drop D E).apply R) ⊗ₖ realDiag winD := by
      ext i j
      simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,kroneckerMap_apply]
      ring
    rw [eq]
    exact hm.kronecker h.1
  have hdom := hm'.add hp
  rw [sub_add_sub_cancel] at hdom
  obtain ⟨T,ht,hg⟩ := binChannel_post U (winAux_state ha) (winAux_state hb) hc
    (((winLift_gram J binTwoE_unit).trans hj).trans
      ((winLift_gram V binTwoE_unit).trans hv).symm) he hc' hdom
  refine ⟨T,fun Z => ?_,hg⟩
  simpa only [winLift_apply,show winAux 1 = vecProj binTwoE from rfl,U,kron_apply,binChannel_drop_iso hv,CPTPMap.id_apply] using ht Z

theorem winReturn_block (hx : ∀ i, IsQuantumState (X i)) (hu : binFailure X < 1)
    (w : BinWitness X Y n m K c) (hk : K ≤ 10) :
    fixedBlocks X Y winAux (n+binFlagCount c (binFailure X)) m := by
  obtain ⟨H,D,E,W,A,B,Z,R,J,V,hA,hB,hJ,hV,hc,pre,post,hm,hi⟩ := w
  obtain ⟨T,hT,hd⟩ := winReturn_marginal hA hB hc hJ hV hm hi hk
  obtain ⟨he,heZ,heX,hq,hq'⟩ := binMiss_data (Z := X 1) (hx 0)
  exact binReduce _ hx hB (winAux_states 0) he heZ heX hq hq' hc
    ((binFlag_count _ hc hq hu).mpr le_rfl) pre post T (hT Z) hd

theorem winReturn_delivery (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hu : binFailure X < 1) (w : BinWitness X Y n m K c) (hk : K ≤ 10) :
    let p := binFlagCount (289/32) (binFailure X)
    let d := n + binFlagCount c (binFailure X)
    (∀ k : ℕ, Exact (fun i => tensorPowerMat (X i) (p+d*k))
      (fun i => tensorPowerMat (Y i) (m*k) ⊗ₖ winAux i)) ∧
    (∀ l : ℕ, plainBlocks X Y l (m*((l-p)/d))) ∧
    (0 < d → ∀ r : ℝ, 0 ≤ r → r < (m:ℝ)/d → EventuallyFloor (plainBlocks X Y) r) := by
  have tx : ∀ i, (X i).trace = 1 := fun i => (hx i).2
  have ty : ∀ i, (Y i).trace = 1 := fun i => (hy i).2
  have tc : ∀ i, (winAux i).trace = 1 := fun i => (winAux_states i).2
  have init := winAux_start hx hu
  have step := winReturn_block hx hu w hk
  exact ⟨binRepeat_keep tx ty init step,binRepeat_all tx ty tc init step,
    fun hd _ hr hl => binRepeat_eventual tx ty tc init step hd hr hl⟩
end QuantumCommon
