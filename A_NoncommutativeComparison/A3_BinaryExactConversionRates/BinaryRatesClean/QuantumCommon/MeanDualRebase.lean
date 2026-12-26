import QuantumCommon.MeanAnchor
import QuantumCommon.Parallel
import QuantumCommon.OrderNonorth

/-! Exact changes of the primary experiments commute with arbitrary
block lengths and leave a returned auxiliary system untouched. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1300000

variable {I J I' J' κ τ : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype I'] [DecidableEq I'] [Fintype J'] [DecidableEq J']
    [Fintype κ] [DecidableEq κ]
    {A : τ → Sq I} {B : τ → Sq J} {X : τ → Sq I'} {Y : τ → Sq J'} {K : τ → Sq κ}
    {n m : ℕ}

theorem mean_plain_transport (hf : Exact A X) (h : plainBlocks X Y n m) (hg : Exact Y B) :
    plainBlocks A B n m :=
  exact_trans (exact_power hf n) (exact_trans h (exact_power hg m))

theorem mean_fixed_transport (hf : Exact A X) (h : fixedBlocks X Y K n m) (hg : Exact Y B) :
    fixedBlocks A B K n m :=
  exact_trans (exact_kron (exact_power hf n) (exact_id K))
    (exact_trans h (exact_kron (exact_power hg m) (exact_id K)))

theorem mean_anchor_transport {i : τ} (hf : Exact A X) (h : anchorBlocks i X Y n m)
    (hg : Exact Y B) : anchorBlocks i A B n m := by
  rcases h with h|⟨L,f,d,D,hi,hd,h⟩
  · exact Or.inl (mean_plain_transport hf h hg)
  · exact Or.inr ⟨L,f,d,D,hi,hd,mean_fixed_transport hf h hg⟩

theorem mean_plain_rebase (ha : Exact A X) (hx : Exact X A) (hb : Exact B Y) (hy : Exact Y B) :
    plainBlocks A B = plainBlocks X Y :=
  funext fun _ => funext fun _ => propext
    ⟨fun h => mean_plain_transport hx h hb,fun h => mean_plain_transport ha h hy⟩

theorem mean_fixed_rebase (ha : Exact A X) (hx : Exact X A) (hb : Exact B Y) (hy : Exact Y B)
    (K : τ → Sq κ) : fixedBlocks A B K = fixedBlocks X Y K :=
  funext fun _ => funext fun _ => propext
    ⟨fun h => mean_fixed_transport hx h hb,fun h => mean_fixed_transport ha h hy⟩

theorem mean_anchor_rebase (ha : Exact A X) (hx : Exact X A) (hb : Exact B Y) (hy : Exact Y B)
    (i : τ) : anchorBlocks i A B = anchorBlocks i X Y :=
  funext fun _ => funext fun _ => propext
    ⟨fun h => mean_anchor_transport hx h hb,fun h => mean_anchor_transport ha h hy⟩

theorem mean_overlap_transport {P : Fin 2 → Sq I} {Q : Fin 2 → Sq J}
    {U : Fin 2 → Sq I'} {V : Fin 2 → Sq J'} (hf : Exact P U) (h : overlapBlocks U V n m)
    (hg : Exact V Q) : overlapBlocks P Q n m := by
  obtain ⟨L,f,d,D,E,hd,he,hn,h⟩ := h
  exact ⟨L,f,d,D,E,hd,he,hn,mean_fixed_transport hf h hg⟩

theorem mean_overlap_rebase {P : Fin 2 → Sq I} {Q : Fin 2 → Sq J}
    {U : Fin 2 → Sq I'} {V : Fin 2 → Sq J'}
    (ha : Exact P U) (hx : Exact U P) (hb : Exact Q V) (hy : Exact V Q) :
    overlapBlocks P Q = overlapBlocks U V :=
  funext fun _ => funext fun _ => propext
    ⟨fun h => mean_overlap_transport hx h hb,fun h => mean_overlap_transport ha h hy⟩

end QuantumCommon
