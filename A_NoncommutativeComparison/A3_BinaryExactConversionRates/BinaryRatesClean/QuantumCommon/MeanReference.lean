import QuantumCommon.MeanWitness
import QuantumCommon.MeanGap
import QuantumCommon.MeanBlockAnchorFixed

/-! Passing from a faithful reference to a dominating reference.
Only one side of the rate comparison has to attain a finite block. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1800000
variable {I J H L κ τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H] [Fintype L] [DecidableEq L] [Fintype κ] [DecidableEq κ]
    {X : τ → Sq I} {Y : τ → Sq J} {A : τ → Sq H} {B : τ → Sq L}
    {K : τ → Sq κ} {n m : ℕ}

theorem mean_witness_rebase (ha : Exact A X) (hx : Exact X A) (hb : Exact B Y) (hy : Exact Y B)
    (i : τ) : witnessBlocks i A B = witnessBlocks i X Y :=
  funext fun _ => funext fun _ => propext
    ⟨fun h => mean_witness_transport hx h hb,fun h => mean_witness_transport ha h hy⟩

theorem mean_reference_plain (i : τ)
    (hx : ∀ j, IsQuantumState (X j)) (hy : ∀ j, IsQuantumState (Y j))
    (hs : ∀ j, supportedIn (X j) (X i)) (ht : ∀ j, supportedIn (Y j) (Y i))
    (hm : 0 < m) (h : plainBlocks X Y n m) :
    plainBlocks Y X m n ↔
      ∀ z ∈ upperBounds (eventualRates (witnessBlocks i Y X)), (n:ℝ)/m ≤ z := by
  obtain ⟨H,f,d,A,hr,ha,hxa,hax⟩ := frame_rebase_cut i hx hs
  obtain ⟨L,g,e,B,hu,hb,hyb,hby⟩ := frame_rebase_cut i hy ht
  rw [mean_plain_rebase hyb hby hxa hax,mean_witness_rebase hyb hby hxa hax,
    mean_witness_eq i hu hb ha]
  exact mean_anchor_iff i hr hu ha hb hm (mean_plain_transport hax h hyb)

theorem mean_reference_fixed (i : τ)
    (hx : ∀ j, IsQuantumState (X j)) (hy : ∀ j, IsQuantumState (Y j))
    (hk : ∀ j, IsQuantumState (K j))
    (hs : ∀ j, supportedIn (X j) (X i)) (ht : ∀ j, supportedIn (Y j) (Y i))
    (hl : ∀ j, supportedIn (K j) (K i)) (hm : 0 < m) (h : fixedBlocks X Y K n m) :
    fixedBlocks Y X K m n ↔
      ∀ z ∈ upperBounds (eventualRates (witnessBlocks i Y X)), (n:ℝ)/m ≤ z := by
  obtain ⟨H,f,d,A,hr,ha,hxa,hax⟩ := frame_rebase_cut i hx hs
  obtain ⟨L,g,e,B,hu,hb,hyb,hby⟩ := frame_rebase_cut i hy ht
  obtain ⟨G,f',d',D,hd,hD,hkd,hdk⟩ := frame_rebase_cut i hk hl
  rw [mean_fixed_rebase hyb hby hxa hax K,mean_witness_rebase hyb hby hxa hax,
    mean_witness_eq i hu hb ha,← mean_anchor_fixed_iff i hr hu hd ha hb hD hm
      (frame_aux_change hdk hkd (mean_fixed_transport hax h hyb))]
  exact ⟨fun u => frame_aux_change hdk hkd u,fun u => frame_aux_change hkd hdk u⟩

theorem mean_witness_rate (i : τ)
    (hx : ∀ j, IsQuantumState (X j)) (hy : ∀ j, IsQuantumState (Y j))
    (hm : 0 < m) (h : witnessBlocks i Y X m n) :
    ∀ z ∈ upperBounds (eventualRates (witnessBlocks i Y X)), (n:ℝ)/m ≤ z := by
  intro z hz
  rcases h with h|⟨K,f,d,D,hk,he,h⟩
  · have hh : z ∈ upperBounds (eventualRates (plainBlocks Y X)) := by
      rintro _ ⟨hr,N,hN⟩
      exact hz ⟨hr,N,fun k hnk => Or.inl (hN k hnk)⟩
    rw [← plain_upper_eq Y X hy hx] at hh
    exact hh ⟨m,n,hm,h,rfl⟩
  · have hh : z ∈ upperBounds (eventualRates (fixedBlocks Y X D)) := by
      rintro _ ⟨hr,N,hN⟩
      exact hz ⟨hr,N,fun k hnk => Or.inr ⟨K,f,d,D,hk,he,hN k hnk⟩⟩
    rw [← block_upper_eq (fixed_stable Y X D (fun j => (hy j).2) (fun j => (hx j).2))] at hh
    exact hh ⟨m,n,hm,h,rfl⟩

theorem mean_reference_both (i : τ)
    (hx : ∀ j, IsQuantumState (X j)) (hy : ∀ j, IsQuantumState (Y j))
    (hs : ∀ j, supportedIn (X j) (X i)) (ht : ∀ j, supportedIn (Y j) (Y i))
    (hm : 0 < m) (h : witnessBlocks i X Y n m) :
    witnessBlocks i Y X m n ↔
      ∀ z ∈ upperBounds (eventualRates (witnessBlocks i Y X)), (n:ℝ)/m ≤ z := by
  refine ⟨mean_witness_rate i hx hy hm,fun hz => ?_⟩
  obtain ⟨H,f,d,A,hr,ha,hxa,hax⟩ := frame_rebase_cut i hx hs
  obtain ⟨L,g,e,B,hu,hb,hyb,hby⟩ := frame_rebase_cut i hy ht
  rw [mean_witness_rebase hyb hby hxa hax,mean_witness_eq i hu hb ha] at hz ⊢
  rcases mean_witness_anchor i hr ha hb (mean_witness_transport hax h hyb) with
    h|⟨G,f',d',D,hd,hD,h⟩
  · exact Or.inl ((mean_anchor_iff i hr hu ha hb hm h).mpr hz)
  · exact Or.inr ⟨G,f',d',D,hd,hD,(mean_anchor_fixed_iff i hr hu hd ha hb hD hm h).mpr hz⟩

end QuantumCommon