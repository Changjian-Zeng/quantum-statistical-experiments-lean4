import QuantumCommon.Laws

namespace CentralTargetRates
open Finset QuantumCommon
open scoped Classical

variable {D : Type} {m k : ℕ}

def MainWord (A : Set D) (k : ℕ) (w : Fin m → D) : Prop :=
  k+1 ≤ (univ.filter fun j => w j ∈ A).card

def IsPick (A : Set D) (S : (Fin m → D) → Fin (k+1) ↪o Fin m) : Prop :=
  (∀ w, MainWord A k w → ∀ j, w (S w j) ∈ A) ∧
  ∀ w v, (∀ j, w j ∈ A ↔ v j ∈ A) → S w = S v

theorem pick_exists (A : Set D) (h : k+1 ≤ m) :
    ∃ S : (Fin m → D) → Fin (k+1) ↪o Fin m, IsPick A S := by
  let R (b : Finset (Fin m)) : Fin (k+1) ↪o Fin m :=
    if hb : k+1 ≤ b.card then (Fin.castLEOrderEmb hb).trans (b.orderEmbOfFin rfl)
    else Fin.castLEOrderEmb h
  refine ⟨fun w => R (univ.filter fun j => w j ∈ A),?_,?_⟩
  · intro w hw j
    unfold R
    unfold MainWord at hw
    simp only [hw,dite_true]
    exact (mem_filter.mp (orderEmbOfFin_mem (univ.filter fun j => w j ∈ A) rfl (Fin.castLEOrderEmb hw j))).2
  · intro w v he
    dsimp only
    rw [filter_congr (fun j _ => he j)]

variable [Fintype D] [DecidableEq D]

theorem fixed_sample (q : Fin m → D → ℝ) (e : Fin k ↪ Fin m) (u : Fin k → D)
    (p : D → ℝ) (h : ∀ j x, q (e j) x = p x * ∑ a, q (e j) a) :
    (∑ w : Fin m → D, if w ∘ e = u then ∏ i, q i (w i) else 0) =
      law p k u * ∑ w : Fin m → D, ∏ i, q i (w i) := by
  let r (i : Fin m) (x : D) := if ∀ j, e j = i → x = u j then q i x else 0
  let b := univ.image e
  have he (w : Fin m → D) : (if w ∘ e = u then ∏ i, q i (w i) else 0) =
      ∏ i, r i (w i) := by
    unfold r
    rw [prod_ite_zero]
    have hh : w ∘ e = u ↔ ∀ i ∈ univ, ∀ j, e j = i → w i = u j := by
      constructor
      · rintro hw i _ j rfl
        exact congrFun hw j
      · intro hw
        exact funext fun j => hw _ (mem_univ _) j rfl
    by_cases hh' : w ∘ e = u
    · simp [hh', hh.mp hh']
    · simp only [hh',mt hh.mpr hh',ite_false]
  have hr (j : Fin k) : ∑ x, r (e j) x = p (u j) * ∑ a, q (e j) a := by
    rw [← h]
    simp [r,e.injective.eq_iff]
  have hd (i) (hi : i ∈ bᶜ) : r i = q i := by
    have hn : ∀ j, e j ≠ i := by simpa [b] using hi
    funext x
    simp [r,hn]
  rw [sum_congr rfl (fun w _ => he w), ← Fintype.prod_sum r, ← Fintype.prod_sum q,
    ← prod_mul_prod_compl b (fun i => ∑ x, r i x),
    ← prod_mul_prod_compl b (fun i => ∑ x, q i x)]
  have ht := prod_congr (s₁ := bᶜ) rfl (fun i hi => congrArg (fun z : D → ℝ => ∑ x, z x) (hd i hi))
  rw [ht]
  unfold b
  rw [prod_image e.injective.injOn,prod_image e.injective.injOn]
  simp only [hr,prod_mul_distrib,law,mul_assoc]

theorem product_sample (q : D → ℝ) (hs : ∑ x, q x = 1) (e : Fin k ↪ Fin m)
    (u : Fin k → D) :
    (∑ w : Fin m → D, if w ∘ e = u then law q m w else 0) = law q k u := by
  have h := fixed_sample (fun _ : Fin m => q) e u q (by simp [hs])
  change _ = _ * ∑ w, law q m w at h
  rwa [law_sum q m hs,mul_one] at h

end CentralTargetRates
