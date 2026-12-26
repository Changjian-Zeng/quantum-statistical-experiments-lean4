import QuantumCommon.BinScreen
import QuantumCommon.BinChannelLift
import QuantumCommon.BinReduce
import QuantumCommon.BinDelivery

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 2100000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K N : ℕ} {c : ℝ}

/-- The certificate contains a preprocessing channel and a decoding channel,
not a channel implementing the requested conversion. The common map on the
anchor is specified by one isometry, chosen before any threshold. -/
structure BinWitness (X : Fin 2 → Sq I) (Y : Fin 2 → Sq G)
    (n m K : ℕ) (c : ℝ) where
  H : Type
  D : Type
  E : Type
  W : Type
  [fh : Fintype H]
  [fd : Fintype D]
  [fe : Fintype E]
  [fw : Fintype W]
  [dh : DecidableEq H]
  [dd : DecidableEq D]
  [de : DecidableEq E]
  [dw : DecidableEq W]
  A : Sq H
  B : Sq D
  Z : Sq W
  R : Sq (D × E)
  J : Matrix H W ℂ
  V : Matrix (D × E) W ℂ
  inState : IsQuantumState A
  outState : IsQuantumState B
  isoJ : Jᴴ * J = 1
  isoV : Vᴴ * V = 1
  scale : 1 ≤ c
  pre : Exact (fun i => tensorPowerMat (X i) n) ![A,J * Z * Jᴴ]
  post : Exact ![B,(CPTPMap.ofIsometry V isoV).apply Z] (fun i => tensorPowerMat (Y i) m)
  marginal : ((c:ℂ) • B - (binChannel_drop D E).apply R).PosSemidef
  screen : BinScreen A R J V K

theorem binWitness_fixed (hx : ∀ i, IsQuantumState (X i)) (w : BinWitness X Y n m K c)
    (hu : binFailure X < 1) (hN : 3*K*(K-1)*(K-2) ≤ N+2) :
    fixedBlocks X Y (binPair N) (n + binFlagCount c (binFailure X)) m := by
  obtain ⟨H,D,E,W,A,B,Z,R,J,V,hA,hB,hJ,hV,hc,pre,post,hm,hi⟩ := w
  have hR : R.PosSemidef := by
    obtain ⟨_,hr,_⟩ := hi
    exact hr.posSemidef
  obtain ⟨T,hT,hd⟩ := binChannel_lift_marginal hA hB hc hJ hV hR hm
    (N := N) (fun t ht => (binScreen_test hJ hV hi hN t ht).posSemidef)
  obtain ⟨he,heZ,heX,hq,hq'⟩ := binMiss_data (Z := X 1) (hx 0)
  exact binReduce _ hx hB (binStart_states N 0) he heZ heX hq hq' hc
    ((binFlag_count _ hc hq hu).mpr le_rfl) pre post T (hT Z) hd

theorem binWitness_delivery (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hu : binFailure X < 1)
    (w : BinWitness X Y n m K c) : BinOutput X Y n m K c :=
  binDelivery hx hy (binStart_auto (binLength K) hx hu)
    (binWitness_fixed hx w hu (N := binLength K) (by unfold binLength; omega))

/-- A strict support gap removes the need to supply any flag parameters. -/
theorem binWitness_strict (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i))
    (h : ¬ LinearMap.range (X 0).mulVecLin ≤ LinearMap.range (X 1).mulVecLin)
    (w : BinWitness X Y n m K c) : BinOutput X Y n m K c :=
  binWitness_delivery hx hy (binMiss_lt (hx 0) h) w

end QuantumCommon
