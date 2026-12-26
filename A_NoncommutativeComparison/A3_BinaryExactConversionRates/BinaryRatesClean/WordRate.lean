import WordSamples

noncomputable section
namespace WordFixed
open Matrix QuantumCommon QCert BlockDiagMemory Real TernaryLift
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 4200000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {a b n : ℕ} {L h t d r C s : ℝ}

theorem mesh_from_sample (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (sx : ∀ i, SpectralFloor (compressed (fcBlock Z a) n i) C)
    (sy : ∀ i, SpectralFloor (compressed (fcBlock Y b) n i) C)
    (lp : 0 ≤ L) (near : NearZero (fcBlock Z a) L)
    (hp : 0 < h) (small : h*L ≤ 1/5) (loss : n*(5*h*L^2) ≤ d)
    (cp : 0 ≤ C) (dp : 0 ≤ d) (width : h*(C-t) ≤ d)
    (cap : ∀ e : ℕ, 0 < e → e ≤ (n+1)^(Fintype.card (Fin a → I)^2) *
      (n+1)^(Fintype.card (Fin b → G)^2) → t+d+log e ≤ s)
    (cmp : WordSamples (fcBlock Z a) (fcBlock Y b) n h t) :
    MeshData Z Y (n*a) (n*b) h s := by
  obtain ⟨w,u,Ψ,rows⟩ := cmp
  obtain ⟨E,fe,de,ne,K,card,hk,dual⟩ := word_kraus w u Ψ
  obtain ⟨pre,_,x⟩ := word_exact (fcBlock Z a) n
  obtain ⟨_,post,y⟩ := word_exact (fcBlock Y b) n
  have hx := x (fcBlock_state hz a)
  have hy' := y (fcBlock_state hy b)
  refine ⟨_,_,w.F,E,u.F,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,fe,de,ne,inferInstance,inferInstance,w.D,w.fd,w.dd,
    w.A,w.X,w.J,compressed (fcBlock Y b) n,u.H,K,C,t,d,cp,dp,width,
    cap _ Fintype.card_pos card,w.state hx,hy',?_,exact_trans post (jdNest Y n b).1,
    w.iso,w.j_iso,fun i j => (w.factor i).trans (w.factor j).symm,w.meet,u.hi,hk,
    fun i => sampled_row hx hy' w u dual i (sx i) (sy i) lp near hp small loss (rows i)⟩
  rw [show (fun i => w.A i*w.X i*(w.A i)ᴴ) = compressed (fcBlock Z a) n from
    funext (w.restore hx)]
  exact exact_trans (jdNest Z n a).2 pre

/-- Only one channel on the two small common subspaces is requested for each selected
    mesh and length. No spectral estimates or additional source states are supplied. -/
theorem rate_of_samples [Nonempty G] (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (Y i)) (hnz : Z 0 * Z 1 ≠ 0) (hny : Y 0 * Y 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (ha : 0 < a) (hb : 0 < b) (hcmp : AtCompare Z Y a b)
    {k₁ : ℕ} (supply : ∀ k : ℕ, k₁ ≤ k → 2 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, 0 < M →
      ∃ N : ℕ, M ≤ N ∧ WordSamples (fcBlock Z a) (fcBlock Y b) N (1/k) (ε*N))
    (hr : 0 ≤ r) (hab : r*a < b) : EventuallyFloor (plainBlocks Z Y) r := by
  obtain ⟨L,lp,near⟩ := word_source (fcBlock_state hz a)
  obtain ⟨A,ap,x⟩ := word_bound (fcBlock_state hz a)
  obtain ⟨B,bp,y⟩ := word_bound (fcBlock_state hy b)
  obtain ⟨D,k₀,scale⟩ := mesh_error L (max A B)
  refine rate_from_rational_mesh hz hy hnz hny h₀ h₁ ha hb hcmp (L := D)
    (k₀ := max k₀ k₁) ?_ hr hab
  intro k hk kt ε ep M mp
  obtain ⟨M',leM,small⟩ := env_cutoff ε ep (Fintype.card (Fin a → I)^2)
    (Fintype.card (Fin b → G)^2) M
  obtain ⟨N,leN,cmp⟩ := supply k ((le_max_right _ _).trans hk) kt (ε/2) (by positivity)
    M' (mp.trans_le leM)
  obtain ⟨hp,hl,dp,hw,loss⟩ := scale k ((le_max_left _ _).trans hk) kt N (ε/2*N) (by positivity)
  refine ⟨N,leM.trans leN, mesh_from_sample hz hy (C := N*max A B)
    (fun i => (x N i).mono (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)))
    (fun i => (y N i).mono (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
    lp near hp hl loss (by positivity) dp hw ?_ cmp⟩
  intro e pe h
  linarith only [small N leN e pe h]

end WordFixed
#print axioms WordFixed.mesh_from_sample
#print axioms WordFixed.rate_of_samples
