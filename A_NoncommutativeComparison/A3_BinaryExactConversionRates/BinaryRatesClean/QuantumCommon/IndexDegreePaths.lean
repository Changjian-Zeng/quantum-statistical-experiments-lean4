import QuantumCommon.IndexDegreeCriterion
import QuantumCommon.IndexRecognition
import QuantumCommon.IndexEntireFrameSupport

/-! A finite family of mean paths tests exchange of commuting experiments.
The paths are independent of the matrices, the bases and the two dimensions. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] {X : τ → Sq ι} {Y : τ → Sq κ} {n m N : ℕ}

/-- The grid is realized by the same list at each chosen point on both sides. -/
def IndexDegreePaths (r : τ) (L : IndexDegreeSamples τ N → List (τ × Set.Icc (0:ℝ) 1)) :
    Prop :=
  ∀ (k : IndexDegreeSamples τ N) {I : Type} [Fintype I] [DecidableEq I] (Z : τ → I → ℝ),
    (∀ t i, 0 < Z t i) → ∃ M, IndexPath (fun t => diagLaw (Z t)) r (L k) M ∧
      M.trace.re = indexDiagReading (Z r) Z (indexDegree_point k)

theorem indexDegree_paths_exist (r : τ) (N : ℕ) :
    ∃ L : IndexDegreeSamples τ N → List (τ × Set.Icc (0:ℝ) 1), IndexDegreePaths r L := by
  choose L hL using fun k : IndexDegreeSamples τ N => indexDegree_point_word r k
  exact ⟨L,hL⟩

omit [Fintype τ] in
theorem indexDegree_support_diagonal (r : τ) (hx : ∀ k, IsQuantumState (X k))
    (hs : ∀ j k, supportedIn (X j) (X k)) (hc : ∀ j k, Commute (X j) (X k)) :
    ∃ (I : Type) (_f : Fintype I) (_d : DecidableEq I) (x : τ → I → ℝ),
      Fintype.card I = (X r).rank ∧ (∀ t i, 0 < x t i) ∧
      Exact X (fun t => diagLaw (x t)) ∧ Exact (fun t => diagLaw (x t)) X := by
  obtain ⟨I,f,d,_,U,hu,ru,_,xu,ux,_,cu⟩ := index_support_frame r hx hs
  obtain ⟨x,hx',_,fx,gx,_⟩ := index_joint_diagonal hu (fun j k => (cu j k).mp (hc j k))
  exact ⟨I,f,d,x,ru r,hx',exact_trans xu fx,exact_trans gx ux⟩

theorem indexDegree_paths_iff (r : τ)
    (hx : ∀ k, IsQuantumState (X k)) (hy : ∀ k, IsQuantumState (Y k))
    (hs : ∀ j k, supportedIn (X j) (X k)) (ht : ∀ j k, supportedIn (Y j) (Y k))
    (hc : ∀ j k, Commute (X j) (X k)) (hd : ∀ j k, Commute (Y j) (Y k))
    (hN : (X r).rank ^ n + (Y r).rank ^ m ≤ N)
    {L : IndexDegreeSamples τ N → List (τ × Set.Icc (0:ℝ) 1)} (hL : IndexDegreePaths r L) :
    (∀ k : IndexDegreeSamples τ N, ∀ {A : Sq ι} {B : Sq κ},
      IndexPath X r (L k) A → IndexPath Y r (L k) B → A.trace.re ^ n = B.trace.re ^ m) ↔
      plainBlocks X Y n m ∧ plainBlocks Y X m n := by
  constructor
  · intro h
    obtain ⟨I,f,d,x,rx,hx',fx,gx⟩ := indexDegree_support_diagonal r hx hs hc
    obtain ⟨J,g,e,y,ry,hy',fy,gy⟩ := indexDegree_support_diagonal r hy ht hd
    rw [← rx, ← ry] at hN
    suffices he : ∀ k : IndexDegreeSamples τ N,
        indexDiagReading (x r) x (indexDegree_point k) ^ n =
        indexDiagReading (y r) y (indexDegree_point k) ^ m by
      obtain ⟨u,v⟩ := (indexDegree_samples_iff r hx' hy' hN).mp he
      exact ⟨mean_plain_transport fx u gy, mean_plain_transport fy v gx⟩
    intro k
    obtain ⟨P,hP,eP⟩ := hL k x hx'
    obtain ⟨Q,hQ,eQ⟩ := hL k y hy'
    obtain ⟨A,hA⟩ := indexPath_exists (fun t => (hx t).1) r (L k)
    obtain ⟨B,hB⟩ := indexPath_exists (fun t => (hy t).1) r (L k)
    have ex := le_antisymm (indexPath_exact hP hA gx) (indexPath_exact hA hP fx)
    have ey := le_antisymm (indexPath_exact hQ hB gy) (indexPath_exact hB hQ fy)
    rw [← eP, ← eQ, ex, ey, h k hA hB]
  · rintro ⟨u,v⟩ k A B hA hB
    exact le_antisymm (indexPath_plain hA hB (hx r).1 (hy r).1 u)
      (indexPath_plain hB hA (hy r).1 (hx r).1 v)

end QuantumCommon
