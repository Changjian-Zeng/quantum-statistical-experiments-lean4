import QuantumCommon.PrefixOrder
import QuantumCommon.PrefixEnergy
import QuantumCommon.TestStrong

/-! The first strong indices control residual and mixed terms. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {F I : Type} [Fintype F] [DecidableEq F] [Fintype I] {d : ℕ}
    (x y : Fin d → F → ℂ) (p q : Fin d → ℝ)
    (hx : ∑ k, vecProj (x k) = 1) (hy : ∑ k, vecProj (y k) = 1)
    (hx' : ∀ k, ∑ t, ‖x k t‖ ^ 2 = 1)
    (hp : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 ≤ q k)
    (hd : Antitone p) (hd' : Antitone q)
    (M : I → Matrix F F ℂ) (hm : ∀ i, (M i).PosSemidef) (hs : ∑ i, M i = 1)
    {u τ : ℝ}

private theorem prefix_scale (i : Fin d) (hτ : τ^2 = 1/(4096*(d : ℝ))) : τ^2 ≤ 1 := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by have := i.isLt; omega)
  rw [hτ]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

include hx hy hp hq hd hd' hm hs in
theorem prefix_test_strong (i j : Fin d) (hu : 0 ≤ u) (hτ : τ^2 = 1/(4096*(d : ℝ)))
    (h : ¬ weakPrefix x y τ i j) :
    min (p i) (u*q j) ≤ 8192*(d : ℝ)*readoutRisk
      (testRow M (∑ k, (p k : ℂ) • vecProj (x k)))
      (testRow M (∑ l, (q l : ℂ) • vecProj (y l))) u := by
  have hd0 : 0 < d := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  unfold weakPrefix at h
  have hb := test_strong x y p q hx hy hp hq hd hd' M hm hs i j hu
    (not_lt.mp h)
  rw [hτ, one_div, inv_mul_le_iff₀ (by positivity)] at hb
  exact hb.trans_eq (by ring)

include hx hy hx' hp hq hd hd' hm hs in
theorem prefix_rest (w : F → ℂ) (hw : ∑ t, ‖w t‖ ^ 2 ≤ 1)
    (i : Fin d) (hu : 0 ≤ u) (hτ : τ^2 = 1/(4096*(d : ℝ)))
    (hz : ∀ l, l < i → star w ⬝ᵥ x l = 0)
    (hz' : ∀ l, weakPrefix x y τ i l → star w ⬝ᵥ y l = 0) :
    min (prefixEnergy x p w) (u * prefixEnergy y q w) ≤ 8192*(d : ℝ)*readoutRisk
      (testRow M (∑ k, (p k : ℂ) • vecProj (x k)))
      (testRow M (∑ l, (q l : ℂ) • vecProj (y l))) u := by
  obtain ⟨j,hj,hfirst⟩ := prefix_first x y hx' hy (prefix_scale i hτ) i
  have ha := prefix_energy x p w hx hp hd hw i hz
  have hb := prefix_energy y q w hy hq hd' hw j fun l h => hz' l ((hfirst l).mpr h)
  exact (min_le_min ha (mul_le_mul_of_nonneg_left hb hu)).trans
    (prefix_test_strong x y p q hx hy hp hq hd hd' M hm hs i j hu hτ hj)

include hx hy hp hq hd hd' hm hs in
theorem prefix_cross (i j i' j' : Fin d) (hu : 0 ≤ u) (hτ : τ^2 = 1/(4096*(d : ℝ)))
    (hw : weakPrefix x y τ i j)
    (hk : ∀ l, weakPrefix x y τ i l ↔ l < j')
    (hl : ∀ l, weakPrefix x y τ l j ↔ l < i') :
    let W := readoutRisk
      (testRow M (∑ k, (p k : ℂ) • vecProj (x k)))
      (testRow M (∑ l, (q l : ℂ) • vecProj (y l))) u
    min (p i) (u*q j') ≤ 8192*(d : ℝ)*W ∧
    min (p i') (u*q j) ≤ 8192*(d : ℝ)*W ∧
    min (p i') (u*q j') ≤ 8192*(d : ℝ)*W := by
  have hj : ¬ weakPrefix x y τ i j' := fun h => (lt_irrefl j') ((hk j').mp h)
  have hi : ¬ weakPrefix x y τ i' j := fun h => (lt_irrefl i') ((hl i').mp h)
  have hboth : ¬ weakPrefix x y τ i' j' := fun h =>
    hj (prefix_down x y τ i j' i' j' ((hl i).mp hw).le le_rfl h)
  have h := fun l r => prefix_test_strong x y p q hx hy hp hq hd hd' M hm hs l r hu hτ
  exact ⟨h _ _ hj, h _ _ hi, h _ _ hboth⟩

end QuantumCommon
