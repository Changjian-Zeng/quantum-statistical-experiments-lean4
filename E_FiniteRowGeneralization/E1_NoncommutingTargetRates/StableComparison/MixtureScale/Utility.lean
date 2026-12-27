import MixtureScale.Base

namespace MixtureScale

set_option maxHeartbeats 1200000

theorem utility {S : Set ℝ} {M : ℝ → ℝ → ℝ → ℝ} (h : Laws S M)
    (all : ∀ x : ℝ, 0 ≤ x → x ∈ S)
    (inc : ∀ n : ℝ, 1 ≤ n → StrictMonoOn (fun p => M p 0 n) I)
    (onto : ∀ n : ℝ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x → x ≤ n → ∃ p ∈ I, M p 0 n = x) :
    ∃ W : ℝ → ℝ, W 0 = 0 ∧ W 1 = 1 ∧ StrictMonoOn W (Set.Ici 0) ∧
      ∀ p ∈ I, ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, 0 ≤ y →
        W (M p x y) = (1-p)*W x + p*W y := by
  classical
  let P := fun n x : ℝ => if e : ∃ p ∈ I, M p 0 n = x then e.choose else 0
  have coord {n x : ℝ} (hn : 1 ≤ n) (hx : 0 ≤ x) (hxn : x ≤ n) :
      P n x ∈ I ∧ M (P n x) 0 n = x := by
    have e := onto n hn x hx hxn
    simpa only [P,dite_eq_left e] using e.choose_spec
  have zero : (0 : ℝ) ∈ I := ⟨le_rfl,zero_le_one⟩
  have origin {n : ℝ} (hn : 1 ≤ n) : P n 0 = 0 := by
    have n0 := zero_le_one.trans hn
    obtain ⟨hp,he⟩ := coord hn le_rfl n0
    exact (inc n hn).injOn hp zero (he.trans (h.left 0 h.zero n (all n n0)).symm)
  have strict {n x y : ℝ} (hn : 1 ≤ n) (hx : 0 ≤ x) (hxy : x < y) (hyn : y ≤ n) :
      P n x < P n y := by
    obtain ⟨hp,he⟩ := coord hn hx (hxy.le.trans hyn)
    obtain ⟨hq,hf⟩ := coord hn (hx.trans hxy.le) hyn
    apply (inc n hn).lt_iff_lt hp hq |>.mp
    simpa only [he,hf] using hxy
  have positive {n : ℝ} (hn : 1 ≤ n) : 0 < P n 1 := by
    simpa only [origin hn] using strict hn le_rfl zero_lt_one hn
  have factor {n m x : ℝ} (hn : 1 ≤ n) (hnm : n ≤ m) (hx : 0 ≤ x) (hxn : x ≤ n) :
      P m x = P n x * P m n := by
    have hm := hn.trans hnm
    have m0 := zero_le_one.trans hm
    obtain ⟨hp,he⟩ := coord hn hx hxn
    obtain ⟨hq,hf⟩ := coord hm (zero_le_one.trans hn) hnm
    obtain ⟨hr,hg⟩ := coord hm hx (hxn.trans hnm)
    have ht : P n x * P m n ∈ I :=
      ⟨mul_nonneg hp.1 hq.1,(mul_le_of_le_one_right hp.1 hq.2).trans hp.2⟩
    apply (inc m hm).injOn hr ht
    have eq := h.segment _ hp _ zero _ hq _ h.zero _ (all m m0)
    rw [h.left _ h.zero _ (all m m0),hf,he,mul_zero,zero_add] at eq
    exact hg.trans eq
  let W := fun x : ℝ => P (max 1 x) x / P (max 1 x) 1
  have patch {m x : ℝ} (hm : 1 ≤ m) (hx : 0 ≤ x) (hxm : x ≤ m) :
      W x = P m x / P m 1 := by
    have hn : 1 ≤ max 1 x := le_max_left _ _
    have hnm := max_le hm hxm
    unfold W
    rw [div_eq_div_iff (positive hn).ne' (positive hm).ne',
      factor hn hnm hx (le_max_right _ _),factor hn hnm zero_le_one hn]
    ring
  refine ⟨W,?_,?_,?_,?_⟩
  · rw [patch (le_refl 1) le_rfl zero_le_one,origin le_rfl,zero_div]
  · rw [patch (le_refl 1) zero_le_one le_rfl,div_self (positive le_rfl).ne']
  · intro x hx y _ hxy
    have hm : 1 ≤ max 1 y := le_max_left _ _
    have hy : y ≤ max 1 y := le_max_right _ _
    rw [patch hm hx (hxy.le.trans hy),patch hm (le_trans hx hxy.le) hy]
    exact div_lt_div_of_pos_right (strict hm hx hxy hy) (positive hm)
  intro p hp x hx y hy
  let m := max 1 (max x y)
  have hm : 1 ≤ m := le_max_left _ _
  have hxm : x ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hym : y ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have sm := all m (zero_le_one.trans hm)
  obtain ⟨hu,eu⟩ := coord hm hx hxm
  obtain ⟨hv,ev⟩ := coord hm hy hym
  have mix : (1-p)*P m x + p*P m y ∈ I := by
    have h₁ := sub_nonneg.mpr hp.2
    refine ⟨add_nonneg (mul_nonneg h₁ hu.1) (mul_nonneg hp.1 hv.1),?_⟩
    have u := mul_le_of_le_one_right h₁ hu.2
    have v := mul_le_of_le_one_right hp.1 hv.2
    linarith
  have eq := h.segment p hp _ hu _ hv _ h.zero m sm
  rw [eu,ev] at eq
  have lower := h.nonneg _ (h.mem p hp x (all x hx) y (all y hy))
  have upper : M p x y ≤ m := by
    rw [eq]
    exact ((inc m hm).monotoneOn mix ⟨zero_le_one,le_rfl⟩ mix.2).trans_eq (h.right 0 h.zero m sm)
  obtain ⟨hw,ew⟩ := coord hm lower upper
  have e : P m (M p x y) = (1-p)*P m x + p*P m y :=
    (inc m hm).injOn hw mix (ew.trans eq)
  rw [patch hm lower upper,patch hm hx hxm,patch hm hy hym,e]
  ring

end MixtureScale
