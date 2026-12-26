import QuantumCommon.AltCut

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}


variable {T : Finset ℚ}

/-- Compress once, before the scale is supplied. The same matrix is a
    witness on both grids at every scale admitting a solution. -/
theorem altGrid_basis (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) (ht : T.Nonempty) (hT : ∀ q ∈ T, WinLabel q) :
    ∃ S : Finset ℚ, S ⊆ T ∧ S.Nonempty ∧ S.card ≤ altDim u.W v.W ∧
      altCut u v S = altCut u v T ∧
      ∃ C, ∀ c : ℝ, 1 ≤ c →
        ((∃ D, WinSDP u v c S D) ↔ altCut u v T ≤ c) ∧
        ((∃ D, WinSDP u v c T D) ↔ altCut u v T ≤ c) ∧
        (WinSDP u v c T C ↔ altCut u v T ≤ c) := by
  classical
  let U := T.powerset.filter fun S => S.Nonempty ∧ S.card ≤ altDim u.W v.W
  have he (S : Finset ℚ) : S ∈ U ↔ S ⊆ T ∧ S.Nonempty ∧ S.card ≤ altDim u.W v.W := by
    simp only [U,Finset.mem_filter,Finset.mem_powerset]
  obtain ⟨a,ha⟩ := ht
  have hn : U.Nonempty := ⟨{a},(he _).mpr ⟨Finset.singleton_subset_iff.mpr ha,
    Finset.singleton_nonempty _,by simp [altDim]⟩⟩
  obtain ⟨S,hS,hm⟩ := Finset.exists_max_image U (altCut u v) hn
  obtain ⟨hst,hs,hc⟩ := (he _).mp hS
  obtain ⟨h₁,C,hC⟩ := altCut_spec hx hy u v hT
  obtain ⟨h₂,D,hD⟩ := altCut_spec hx hy u v (T := S) (fun i hi => hT i (hst hi))
  have hst' : altCut u v S ≤ altCut u v T := by
    have h := (hC _ h₁).1.mpr le_rfl
    exact (hD _ h₁).2.mp ⟨C,h.1,h.2.1,h.2.2.1,fun z hz => h.2.2.2 z (hst hz)⟩
  have hts : altCut u v T ≤ altCut u v S := by
    obtain ⟨_,P,hpt,hp,hcard,hiff,_⟩ := altGrid_exact hx hy u v (altCut u v S) T ⟨a,ha⟩
    have hh := hm P ((he _).mpr ⟨hpt,hp,hcard⟩)
    obtain ⟨_,_,hP⟩ := altCut_spec hx hy u v (T := P) (fun i hi => hT i (hpt hi))
    exact (hC _ h₂).2.mp (hiff.mpr ((hP _ h₂).2.mpr hh))
  have eq := le_antisymm hst' hts
  exact ⟨S,hst,hs,hc,eq,C,fun d hd =>
    ⟨by rw [← eq]; exact (hD d hd).2,(hC d hd).2,(hC d hd).1⟩⟩

theorem altNet_nonempty {N : ℕ} (hN : 2 ≤ N) : (winNetNat N).Nonempty := by
  obtain ⟨q,hq,_⟩ := winNetNat_close hN 0 (by constructor <;> norm_num)
  exact ⟨q,hq⟩

end QuantumCommon
