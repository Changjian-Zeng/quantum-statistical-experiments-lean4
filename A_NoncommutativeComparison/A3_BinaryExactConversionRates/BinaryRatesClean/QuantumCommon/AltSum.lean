import QuantumCommon.AltSparse
import QuantumCommon.AltQuadRat

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}


/-- A sum of rank-one tests with rational real and imaginary parts. -/
def altSum (u : WinFace X) (v : WinFace Y) (c : ℝ)
    {T : Finset ℚ} (q : Fin m → T) (z : Fin m → u.W → ℚ × ℚ) (C : Sq (u.W × v.W)) : ℝ :=
  ∑ i, altQuad u v c (q i) (altRatVec (z i)) C

theorem altSum_continuous (u : WinFace X) (v : WinFace Y) (c : ℝ)
    {T : Finset ℚ} (q : Fin m → T) (z : Fin m → u.W → ℚ × ℚ) :
    Continuous (altSum u v c q z) :=
  continuous_finsetSum _ fun _ _ => altQuad_continuous _ _ _ _ _

theorem altSum_line (u : WinFace X) (v : WinFace Y) (c : ℝ)
    {T : Finset ℚ} (q : Fin m → T) (z : Fin m → u.W → ℚ × ℚ)
    (C D : Sq (u.W × v.W)) (a b : ℝ) (hab : a+b=1) :
    altSum u v c q z (a • C + b • D) = a * altSum u v c q z C + b * altSum u v c q z D := by
  simp only [altSum,altQuad_line u v c _ _ C D a b hab,Finset.sum_add_distrib,Finset.mul_sum]

theorem altSum_iff (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (u : WinFace X) (v : WinFace Y) (c : ℝ) (T : Finset ℚ) :
    (∀ C, ¬ WinSDP u v c T C) ↔
    ∃ m : ℕ, m ≤ altDim u.W v.W ∧ ∃ (q : Fin m → T) (z : Fin m → u.W → ℚ × ℚ),
      ∀ C ∈ altDomain u v, altSum u v c q z C < 0 := by
  constructor
  · intro h
    obtain ⟨S,hS,w,hw,ε,hε,he⟩ := (altRead_sparse hx hy u v c T).mp h
    let e := S.equivFin.symm
    let q := fun i => (e i).val.1
    let x := fun i => Real.sqrt (w (e i).val) • (e i).val.2
    refine ⟨_,hS,q,?_⟩
    apply altQuad_rat u v c (fun i => (q i).val) x
    intro C hC
    have ht := (he C hC).trans_lt (neg_neg_of_pos hε)
    rw [← Finset.sum_coe_sort S (fun i => w i * altRead u v c i C),
      ← e.sum_comp] at ht
    refine lt_of_eq_of_lt (Finset.sum_congr rfl ?_) ht
    intro i _
    exact altQuad_sqrt _ _ _ _ _ _ _ (hw _)
  · rintro ⟨m,_,q,z,h⟩ C hC
    obtain ⟨hD,hq⟩ := (altRead_iff hx hy u v c T C).mp hC
    exact (h C hD).not_ge (Finset.sum_nonneg (fun i _ => hq (q i,altRatVec (z i))))

end QuantumCommon
