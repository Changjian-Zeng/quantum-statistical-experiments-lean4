import AnchorColumns

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed RegularBridge WindowBridge
open Real ConsumerResolvent
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 5600000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n : ℕ} {h g t : ℝ}

theorem weak_samples (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : Charts Z) (v : Charts Y) (w : Charts (WordFixed.compressed Z n))
    (y : Charts (WordFixed.compressed Y n)) [Nonempty y.F]
    (hp : 0 < h) (grid : GivenGrid u v n h g)
    (ht : g/4*n + log (Fintype.card y.F) ≤ t) :
    CompressedSamples Z Y n h t := by
  obtain ⟨Γ,e,net⟩ := grid
  let c := u.ready hz w
  let b := v.ready hy y
  refine ⟨w,y,direct_map c Γ b,direct_anchor hz hy u v w y e,?_⟩
  have sign (s : ℝ) (hs : SignedNode h s) (lo : -1 < s) (hi : s < 1) (ne : s ≠ 0) :=
    direct_sign c Γ b (w.form_pos ((word_exact Z n).2.2 hz) 1 s)
      (y.form_pos ((word_exact Y n).2.2 hy) 1 s)
      lo hi ne (net s hs) (u.root_data hz w 1 s).1 (u.root_data hz w 1 s).2.1
      (u.root_data hz w 1 s).2.2 (v.root_data hy y 1 s).2.2 ht
  intro s hs
  have ⟨sp,su⟩ := node_range hp hs
  exact ⟨(sign s (Or.inl hs) (by linarith) su sp.ne').1 sp,
    (sign (-s) (Or.inr (by rwa [neg_neg])) (by linarith) (by linarith)
      (neg_ne_zero.mpr sp.ne')).2 (by linarith)⟩

theorem weak_supplies (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hm : HasMeet Y) (u : Charts Z) (v : Charts Y) (hp : 0 < h) (gp : 0 < g)
    (supply : ∀ M : ℕ, 0 < M → ∃ N : ℕ, M ≤ N ∧ GivenGrid u v N h g)
    (M : ℕ) (mp : 0 < M) :
    ∃ N : ℕ, M ≤ N ∧ CompressedSamples Z Y N h (g*N) := by
  obtain ⟨M',e,scale⟩ := env_cutoff g gp (Fintype.card G ^ 2) 0 M
  obtain ⟨N,f,grid⟩ := supply M' (mp.trans_le e)
  obtain ⟨w⟩ := charts_exist (WordFixed.compressed Z N)
  obtain ⟨y⟩ := charts_exist (WordFixed.compressed Y N)
  have ny := word_nonempty hy hm y
  refine ⟨N,e.trans f,weak_samples hz hy u v w y hp grid ?_⟩
  have l := scale N f (Fintype.card y.F) Fintype.card_pos (by
    rw [pow_zero,mul_one]
    exact y.size.trans (card_pairClass G N))
  linarith only [l,show 0 ≤ g*N by positivity]

end AnchorLift
#print axioms AnchorLift.weak_samples
#print axioms AnchorLift.weak_supplies
