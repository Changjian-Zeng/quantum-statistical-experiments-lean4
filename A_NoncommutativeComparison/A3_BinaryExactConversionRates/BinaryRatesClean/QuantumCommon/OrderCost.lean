import QuantumCommon.OrderSize
import QuantumCommon.OrderScaleCosSize
import QuantumCommon.OrderSourceChain
import QuantumCommon.OrderShortSine

/-! Two-sided finite-size bounds for a binary experiment. The lower
bound allows quantum auxiliary states. The upper bound uses strictly
positive diagonal states and an actual common channel. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory Filter
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B P : Sq I} {K L S : Sq J} {x y a s : ℝ} {n m : ℕ}

variable {r : ℝ}

def phaseDimensions (r : ℝ) (n m : ℕ) : Set ℕ :=
  {d | ∃ (κ : Type) (_f : Fintype κ) (_e : DecidableEq κ) (K L : Sq κ),
    Fintype.card κ = d ∧ IsQuantumState K ∧ IsQuantumState L ∧ K*L ≠ 0 ∧
    fixedBlocks (crossPair ((4/5)^r) ((4/5)^r)) (binaryRows criticalA criticalB)
      (binaryRows K L) n m}

def phaseCost (r : ℝ) (n m : ℕ) := sInf (phaseDimensions r n m)

theorem diagonal_path_upper (hr : 0 < r) (hm : 0 < m)
    (hgap : (m:ℝ) < r*n) (hsmall : r*n - m ≤ 1) :
    ∃ D : ℕ, 2 ≤ D ∧ (D:ℝ) ≤ 12 * √((m:ℝ)/(r*n-m)) ∧
      ∃ p q : Fin D → ℝ, (∀ i, 0 < p i) ∧ (∀ i, 0 < q i) ∧
        let K := diagonal (fun i => (p i:ℂ))
        let L := diagonal (fun i => (q i:ℂ))
        IsQuantumState K ∧ IsQuantumState L ∧ SharedRange K L ∧
        fixedBlocks (crossPair ((4/5)^r) ((4/5)^r)) (binaryRows criticalA criticalB)
          (binaryRows K L) n m := by
  obtain ⟨D,hD,hs,hw⟩ := scale_cos_size hm hgap hsmall
  obtain ⟨hx,p,q,t,hp,hq,sp,sq,ht,h₀,h₁,h⟩ := short_sine hD
  obtain ⟨hk,hl,hi,hb⟩ := source_chain hx hp hq sp sq ht h₀ h₁ h
  have hpr : (4/5:ℝ)^r ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨rpow_pos_of_pos (by norm_num) r,(rpow_lt_one (by norm_num) (by norm_num) hr).le⟩
  exact ⟨D,hD,hs,p,q,hp,hq,hk,hl,hi,repeated_chain hpr ⟨hx.1,hx.2.le⟩ hw hb⟩

theorem critical_dimension_law (hr : 0 < r) (hm : 0 < m)
    (hgap : (m:ℝ) < r*n) (hsmall : r*n - m ≤ 1) :
    IsLeast (phaseDimensions r n m) (phaseCost r n m) ∧
    √((m:ℝ)/(r*n-m)) < 15 * (phaseCost r n m:ℝ) ∧
    (phaseCost r n m:ℝ) ≤ 12 * √((m:ℝ)/(r*n-m)) := by
  obtain ⟨D,_,hd,p,q,_,_,hk,hl,hi,h⟩ := diagonal_path_upper hr hm hgap hsmall
  have hu : D ∈ phaseDimensions r n m :=
    ⟨Fin D,inferInstance,inferInstance,_,_,Fintype.card_fin D,hk,hl,
      shared_product_ne hk.1 hi,h⟩
  have hmin : IsLeast (phaseDimensions r n m) (phaseCost r n m) :=
    ⟨Nat.sInf_mem ⟨D,hu⟩,fun _ hi => Nat.sInf_le hi⟩
  refine ⟨hmin,?_,le_trans (by exact_mod_cast hmin.2 hu : (phaseCost r n m:ℝ) ≤ D) hd⟩
  obtain ⟨κ,f,e,K,L,hcard,hk',hl',hne,h'⟩ := hmin.1
  rw [← hcard]
  exact floor_dimension_lower hr hm hgap hsmall hk' hl' hne h'

end QuantumCommon
