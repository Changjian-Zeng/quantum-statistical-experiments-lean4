import DirectRead
import ChartRoot
import WordRate

noncomputable section
namespace WordFixed
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge Real ConsumerResolvent
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 5600000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n : ℕ} {h g t : ℝ}

def Charts.columns (u : Charts Z) (w : Charts (WordFixed.compressed Z n)) :=
  cutColumn (basisK (wordBasis I n)) (rect u.H n) w.H

theorem Charts.ready (u : Charts Z) (hz : ∀ i, IsQuantumState (Z i))
    (w : Charts (WordFixed.compressed Z n)) : LeftData (u.columns w) :=
  (cut_data (fcBlock_state hz n) w.hi (word_cut_rect hz u w)).2.2.2

theorem Charts.form_pos (u : Charts Z) (hz : ∀ i, IsQuantumState (Z i))
    (i : Fin 2) (s : ℝ) : 0 ≤ u.form i s := by
  obtain ⟨M,fm,v,E,a⟩ := atAngle_spectrum (u.state hz i).1
  rw [u.form_eq hz i a]
  exact expo_nonneg (effect_pos a (u.J i)) _ _

theorem Charts.root_data (u : Charts Z) (hz : ∀ i, IsQuantumState (Z i))
    (w : Charts (WordFixed.compressed Z n)) (i : Fin 2) (s : ℝ) :
    let W := u.columns w
    u.root n i s ∈ leftSpace W ∧ (u.root n i s)ᴴ ∈ leftSpace W ∧
      ∀ j, W j * w.form i s = weightedForm (RegularBridge.colMass W) s (u.root n i s) * W j := by
  have e : rect u.H n * (rect u.H n)ᴴ = tensorPowerMat (u.H*u.Hᴴ) n := by
    rw [rect_star,rect_mul]
    rfl
  have m := u.root_orbit hz n i s
  have a := word_left_chart hz u w (rect_isometry u.hi n) e m
  exact ⟨a.1,a.2,word_weight hz u w (rect_isometry u.hi n) e i s m (u.root_gram hz n i s)⟩

/-- One original channel for the entire signed grid. The test spaces have the
    original common dimensions raised to the n-th power. -/
def OriginalGrid (u : Charts Z) (v : Charts Y) (n : ℕ) (h g : ℝ) : Prop :=
  ∃ Γ : CPTPMap (Fin n → u.F) (Fin n → v.F), ∀ i s, SignedNode h s →
    GridEstimate Γ (u.root n i s) (v.root n i s) n g s

theorem direct_samples (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : Charts Z) (v : Charts Y) (w : Charts (WordFixed.compressed Z n))
    (y : Charts (WordFixed.compressed Y n)) [Nonempty y.F]
    (hp : 0 < h) (grid : OriginalGrid u v n h g)
    (ht : g/4*n + log (Fintype.card y.F) ≤ t) :
    WordSamples Z Y n h t := by
  obtain ⟨Γ,net⟩ := grid
  let c := u.ready hz w
  let b := v.ready hy y
  refine ⟨w,y,direct_map c Γ b,?_⟩
  intro i
  have sign (s : ℝ) (hs : SignedNode h s) (lo : -1 < s) (hi : s < 1) (ne : s ≠ 0) :=
    direct_sign c Γ b (w.form_pos ((word_exact Z n).2.2 hz) i s)
      (y.form_pos ((word_exact Y n).2.2 hy) i s)
      lo hi ne (net i s hs) (u.root_data hz w i s).1 (u.root_data hz w i s).2.1
      (u.root_data hz w i s).2.2 (v.root_data hy y i s).2.2 ht
  intro s hs
  have ⟨sp,su⟩ := node_range hp hs
  exact ⟨(sign s (Or.inl hs) (by linarith) su sp.ne').1 sp,
    (sign (-s) (Or.inr (by rwa [neg_neg])) (by linarith) (by linarith)
      (neg_ne_zero.mpr sp.ne')).2 (by linarith)⟩

theorem samples_of_grid (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hm : HasMeet Y) (u : Charts Z) (v : Charts Y) (hp : 0 < h) (gp : 0 < g)
    (supply : ∀ M : ℕ, 0 < M → ∃ N : ℕ, M ≤ N ∧ OriginalGrid u v N h g)
    (M : ℕ) (mp : 0 < M) :
    ∃ N : ℕ, M ≤ N ∧ WordSamples Z Y N h (g*N) := by
  obtain ⟨M',e,scale⟩ := env_cutoff g gp (Fintype.card G ^ 2) 0 M
  obtain ⟨N,f,grid⟩ := supply M' (mp.trans_le e)
  obtain ⟨w⟩ := charts_exist (WordFixed.compressed Z N)
  obtain ⟨y⟩ := charts_exist (WordFixed.compressed Y N)
  have ny := word_nonempty hy hm y
  refine ⟨N,e.trans f,direct_samples hz hy u v w y hp grid ?_⟩
  have l := scale N f (Fintype.card y.F) Fintype.card_pos (by
    rw [pow_zero,mul_one]
    exact y.size.trans (card_pairClass G N))
  linarith only [l,show 0 ≤ g*N by positivity]

end WordFixed
#print axioms WordFixed.Charts.columns
#print axioms WordFixed.Charts.ready
#print axioms WordFixed.Charts.form_pos
#print axioms WordFixed.Charts.root_data
#print axioms WordFixed.OriginalGrid
#print axioms WordFixed.direct_samples
#print axioms WordFixed.samples_of_grid
