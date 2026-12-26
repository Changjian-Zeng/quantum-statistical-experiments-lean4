import QuantumCommon.CrossTarget
import QuantumCommon.EdgeOpen

/-! Characterization of all strictly lower operational rates.
It does not require a uniform lower bound for the target profile. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory Filter Real
open scoped ComplexOrder
set_option maxHeartbeats 1500000
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I}
  {x y : ℝ}

theorem edge_interior (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) : edgeSeg x y s ∈ Set.Ioo (0:ℝ) 1 := by
  rw [edgeSeg,ite_eq_left (And.intro hx.1 hy.1)]
  refine ⟨mul_pos hx.1 (exp_pos _),?_⟩
  rcases le_total y x with h | h
  · exact lt_of_le_of_lt (mul_le_of_le_one_right hx.1.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hs.1 (Real.log_nonpos (div_pos hy.1 hx.1).le
      ((div_le_one hx.1).mpr h))))) hx.2
  · have hlog := Real.log_nonneg ((one_le_div hx.1).mpr h)
    have he := Real.exp_le_exp.mpr (mul_le_of_le_one_left hlog hs.2)
    rw [Real.exp_log (div_pos hy.1 hx.1)] at he
    have ht := mul_le_mul_of_nonneg_left he hx.1.le
    rw [mul_div_cancel₀ _ hx.1.ne'] at ht
    exact ht.trans_lt hy.2

theorem cross_spectrum (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (r : ℝ) (hr : 0 ≤ r) :
    let test := ∀ s ∈ Set.Icc (0:ℝ) 1, edgeSeg x y s ≤ commonProfile A B s ^ r
    let X := crossPair x y
    let Y := binaryRows A B
    (test ↔ ∀ a : ℝ, 0 ≤ a → a < r → EventuallyFloor (plainBlocks X Y) a) ∧
    (test ↔ ∀ a : ℝ, 0 ≤ a → a < r → EventuallyFloor (sharedBlocks X Y) a) := by
  have h₁ : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2.le⟩
  have h₂ : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy.1.le,hy.2.le⟩
  have ht : BlockStable (plainBlocks (crossPair x y) (binaryRows A B)) := by
    apply plain_stable
    · intro i
      fin_cases i
      · exact (crossLeft_state h₁).2
      · exact (crossRight_state h₂).2
    · intro i
      fin_cases i
      · exact ha.2
      · exact hb.2
  let p (i : Set.Icc (0:ℝ) 1) := edgeSeg x y i
  let q (i : Set.Icc (0:ℝ) 1) := commonProfile A B i
  have e : (∀ s ∈ Set.Icc (0:ℝ) 1, edgeSeg x y s ≤ commonProfile A B s ^ r) ↔
      (∀ i, p i ≤ q i ^ r) :=
    ⟨fun h i => h _ i.2,fun h s hs => h ⟨s,hs⟩⟩
  have h := open_rate_iff (p:=p) (q:=q) (G:=sharedBlocks (crossPair x y) (binaryRows A B))
    (fun i => edge_interior hx hy i.2)
    (fun i => ⟨profile_nn ha.1 hb.1 _ i.2,profile_le_one ha hb i.2⟩)
    ht (fun _ _ h => ordinary_shared h)
    (fun n m h i => by
      have a := shared_profile_order_all (crossLeft_state h₁) (crossRight_state h₂) ha hb h _ i.2
      rw [cross_profile h₁ h₂ i.2] at a
      exact a)
    (fun n m _ hm h =>
      ((eventually_gt_atTop (0:ℕ)).and
        (cross_to_eventually (n:=n) ⟨hx.1,hx.2.le⟩ ⟨hy.1,hy.2.le⟩ ha hb hm
          fun s hs => h ⟨s,hs⟩)).exists) r hr
  exact ⟨e.trans h.1,e.trans h.2⟩

end QuantumCommon
