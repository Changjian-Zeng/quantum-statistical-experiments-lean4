import SmallWindows

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}


/-- All normalized positive matrices that realize the specified row. -/
def altDomain (u : WinFace X) (v : WinFace Y) : Set (Sq (u.W × v.W)) :=
  {C | WinSDP u v 1 ∅ C}

theorem altDomain_iff (u : WinFace X) (v : WinFace Y) (C : Sq (u.W × v.W)) (c : ℝ) :
    C ∈ altDomain u v ↔ WinSDP u v c ∅ C := by
  simp [altDomain, WinSDP]

theorem altDomain_compact (u : WinFace X) (v : WinFace Y) :
    IsCompact (altDomain u v) :=
  (winSDP_compact (I := u.W) (J := v.W)).of_isClosed_subset
    (winSDP_closed u v 1 ∅) (fun _ h => ⟨h.1,h.2.1⟩)

theorem altDomain_nonempty (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) : (altDomain u v).Nonempty := by
  have ha := (winFace_full u hx).2.1
  have hb := (winFace_full v hy).2.1
  obtain ⟨Ψ,hΨ⟩ := constant_state_channel u.W v.core ⟨hb.1.posSemidef,hb.2⟩
  exact ⟨_,winSDP_iff.mpr ⟨Ψ,rfl,by rw [hΨ,ha.2,one_smul],by simp⟩⟩

omit [DecidableEq I] [Fintype G] [DecidableEq G] in
theorem altChoi_mix (C D : Sq (I × G)) (Z : Sq I) (a b : ℝ) :
    linearOfChoi (a • C + b • D) Z = a • linearOfChoi C Z + b • linearOfChoi D Z := by
  ext i j : 1
  simp [linearOfChoi,mul_add,Finset.sum_add_distrib,mul_left_comm,Finset.smul_sum]

theorem altDomain_convex (u : WinFace X) (v : WinFace Y) : Convex ℝ (altDomain u v) := by
  intro C hC D hD a b ha hb hab
  refine ⟨(hC.1.smul ha).add (hD.1.smul hb),?_,?_,by simp⟩
  · intro i j
    simp only [Matrix.add_apply,Matrix.smul_apply,Finset.sum_add_distrib,
      ← Finset.smul_sum,hC.2.1 i j,hD.2.1 i j,← add_smul,hab,one_smul]
  · rw [altChoi_mix,hC.2.2.1,hD.2.2.1,← add_smul,hab,one_smul]

end QuantumCommon
