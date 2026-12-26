import QuantumCommon.CornerExact
import QuantumCommon.CornerSupport
import QuantumCommon.CornerFill
import QuantumCommon.CyclicEmbed
import QuantumCommon.OrbitPhysicalClassical

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open CatalystCenterPetz
variable {N k : ℕ} {σ : Type} {d : Fin N → ℝ}
    {X : σ → Matrix (Fin N) (Fin N) ℂ} {E A B : Matrix (Fin N) (Fin N) ℂ}

variable [Fintype σ]

omit [Fintype σ] in
theorem zero_resolution (hk : 1 ≤ k) (hz : ∀ i, X i = 0) : smallResolution k X := by
  refine ⟨N,fun i => single i i 1,?_,?_,sum_single_one⟩
  · intro j i
    rw [hz,zero_mul,mul_zero]
  · intro j
    have he : single j j (1 : ℂ) = single j () (1 : ℂ) * single () j (1 : ℂ) := by simp
    change (single j j (1 : ℂ)).rank ≤ k
    rw [he]
    exact (rank_mul_le_left _ _).trans ((show (single j () (1:ℂ)).rank ≤ 1 by
      simpa using rank_le_card_width (single j () (1:ℂ))).trans hk)

theorem positive_resolution (hn : 0 < N) (hx : ∀ i, (X i).PosSemidef)
    (h : RankExact k X X) : smallResolution k X := by
  classical
  let _ : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  have hk : 1 ≤ k := rankExact_one_le h
  by_cases hz : (∑ i, X i) = 0
  · apply zero_resolution hk
    intro i
    have hh : X i ≤ ∑ j, X j := Finset.single_le_sum (f := X)
      (fun j _ => (hx j).nonneg) (Finset.mem_univ i)
    exact le_antisymm (hh.trans_eq hz) (hx i).nonneg
  obtain ⟨m,hm,_,V,hv,he,hp⟩ := corner_common_support X hx hz
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let Y := fun i => Vᴴ * X i * V
  have hy (i) : (Y i).IsHermitian := ((hx i).conjTranspose_mul_mul_same V).isHermitian
  have hy' : RankExact k Y Y := by
    apply (rankExact_isometry_iff Y V hv).mp
    rw [show (fun i => V * Y i * Vᴴ) = X from (funext he).symm]
    exact h
  have hc := faithful_resolution hm (cornerAugment_hermitian Y hy) none
    (show (cornerAugment Y none).PosDef from hp) ((cornerAugment_rankExact_iff Y).mpr hy')
  unfold smallResolution at hc
  rw [cornerAugment_rowComm] at hc
  obtain ⟨r,K,hc,hr,hu⟩ := hc
  obtain ⟨t,L,hc',hr',hu',_⟩ := corner_fill X Y V hv he K hc hr hu hk
  exact ⟨t,L,hc',hr',hu'⟩

/-- Finite positive families may have arbitrary, different supports. -/
theorem finite_block_iff (hn : 0 < N) (hx : ∀ i, (X i).PosSemidef) :
    RankExact k X X ↔ blockBound k X := by
  have hh (i) := (hx i).isHermitian
  exact ⟨fun h _ he => resolution_bounds_minimal hh (positive_resolution hn hx h) he,
    fun h => resolution_rank hh (minimal_resolution hn hh h)⟩

end QuantumCommon
