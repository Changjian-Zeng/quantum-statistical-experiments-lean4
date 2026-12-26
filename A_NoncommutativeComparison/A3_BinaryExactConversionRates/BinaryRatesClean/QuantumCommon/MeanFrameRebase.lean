import QuantumCommon.MeanFrameSupport
import QuantumCommon.MeanBlockCompress
import QuantumCommon.MeanAnchor

/-! Compress a returned auxiliary to the support of any dominating
label. Its operative substitution uses one forward and one reverse
channel, so no additional copy of the auxiliary is required. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {I J κ ν τ : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    {X : τ → Sq I} {Y : τ → Sq J} {K : τ → Sq κ} {D : τ → Sq ν} {n m : ℕ}

theorem frame_rebase_isometry (i : τ) (hk : ∀ j, IsQuantumState (K j))
    (hs : ∀ j, supportedIn (K j) (K i)) :
    ∃ (H : Type) (_f : Fintype H) (_d : DecidableEq H) (_n : Nonempty H) (V : Matrix κ H ℂ),
      let C := fun j => Vᴴ * K j * V
      Vᴴ * V = 1 ∧ (∀ j, V * Vᴴ * K j = K j) ∧
      (C i).PosDef ∧ (∀ j, IsQuantumState (C j)) ∧ Exact K C ∧ Exact C K := by
  have hne : K i ≠ 0 := by
    intro e
    have h := (hk i).2
    rw [e,trace_zero] at h
    exact zero_ne_one h
  obtain ⟨H,f,d,z,V,hv,he,hp⟩ := frame_support_single (hk i).1 hne
  have hfix (j : τ) : V * Vᴴ * K j = K j := domain_fix (hk j).1 (hk i).1 (hs j) he
  obtain ⟨h₁,h₂⟩ := mean_isometry_exact V (fun j => (hk j).1) hv hfix
  exact ⟨H,f,d,z,V,hv,hfix,hp,positive_valid (exact_positive h₁) hk,h₁,h₂⟩

theorem frame_rebase_cut (i : τ) (hk : ∀ j, IsQuantumState (K j))
    (hs : ∀ j, supportedIn (K j) (K i)) :
    ∃ (H : Type) (_f : Fintype H) (_d : DecidableEq H) (D : τ → Sq H),
      (D i).PosDef ∧ (∀ j, IsQuantumState (D j)) ∧ Exact K D ∧ Exact D K := by
  obtain ⟨H,f,d,z,V,_,_,hp,hq,h₁,h₂⟩ := frame_rebase_isometry i hk hs
  exact ⟨H,f,d,fun j => Vᴴ * K j * V,hp,hq,h₁,h₂⟩

theorem frame_aux_change (h₁ : Exact D K) (h₂ : Exact K D)
    (h : fixedBlocks X Y K n m) : fixedBlocks X Y D n m :=
  exact_trans (exact_kron (exact_id (fun j => tensorPowerMat (X j) n)) h₁)
    (exact_trans h (exact_kron (exact_id (fun j => tensorPowerMat (Y j) m)) h₂))

theorem frame_rebase (i : τ) (hk : ∀ j, IsQuantumState (K j))
    (hs : ∀ j, supportedIn (K j) (K i)) (h : fixedBlocks X Y K n m) :
    anchorBlocks i X Y n m := by
  obtain ⟨H,f,d,D,hp,hq,h₁,h₂⟩ := frame_rebase_cut i hk hs
  exact Or.inr ⟨H,f,d,D,hp,hq,frame_aux_change h₂ h₁ h⟩

end QuantumCommon
