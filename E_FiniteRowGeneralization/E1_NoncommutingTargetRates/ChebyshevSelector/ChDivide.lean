import ChChoose

namespace ChebyshevSelector
open Polynomial Finset Real
variable {m K L s n : ℕ}

structure Selector (m K L : ℕ) (c : ℕ → ℝ[X]) : Prop where
  total : ∑ s ∈ range (L+1), BinPoly s * c s = 1
  pos : ∀ s ≤ L, ∀ t : ℝ, s ≤ t → t ≤ m → 0 ≤ (c s).eval t
  exact_low : ∀ s < L, ∀ t : ℕ, s ≤ t → t ≤ K →
    (c s).eval (t:ℝ) = ite (t = s) 1 0
  tail : ∀ s < L, ∀ t : ℝ, K ≤ t → t ≤ m →
    (c s).eval t ≤ exp (-20 * K * ScaleLog m K)
  deg : ∀ s ≤ L, ((c s).natDegree:ℝ) ≤ 1400 * √((m:ℝ)*K) * ScaleLog m K

scoped notation "ShiftBin" => (fun (a n : ℕ) =>
  Polynomial.comp (BinPoly n) (Polynomial.X - Polynomial.C (a:ℝ)))

theorem shift_eval (a n : ℕ) (t : ℝ) :
    (ShiftBin a n).eval t = (BinPoly n).eval (t-a) := by
  rw [eval_comp,eval_sub,eval_X,eval_C]

theorem shift_dvd (a n : ℕ) (P : ℝ[X])
    (h : ∀ i < n, P.eval ((a:ℝ)+i) = 0) : ShiftBin a n ∣ P := by
  induction n generalizing P with
  | zero => simp
  | succ n ih =>
    have hd : X - C ((a:ℝ)+n) ∣ P := dvd_iff_isRoot.mpr (h n (by omega))
    obtain ⟨R,rfl⟩ := hd
    have hr (i : ℕ) (hi : i < n) : R.eval ((a:ℝ)+i) = 0 := by
      have ht := h i (by omega)
      rw [eval_mul,eval_sub,eval_X,eval_C] at ht
      have hil : (i:ℝ) < n := by exact_mod_cast hi
      exact (mul_eq_zero.mp ht).resolve_left (by linarith)
    obtain ⟨Q,hQ⟩ := ih R hr
    have he := congrArg (fun Z : ℝ[X] => Z.comp (X - C (a:ℝ))) (bin_step n)
    simp only [mul_comp,C_comp,sub_comp,X_comp] at he
    refine ⟨C ((n:ℝ)+1) * Q,?_⟩
    rw [hQ,← mul_assoc ((BinPoly (n+1)).comp _)]
    simp only [mul_comp,C_comp]
    rw [he,map_add]
    ring

theorem shift_quot (a n : ℕ) (P : ℝ[X]) (h : ∀ i < n, P.eval ((a:ℝ)+i) = 0) :
    ∃ w : ℝ[X], w.natDegree ≤ P.natDegree ∧ P = ShiftBin a n * w := by
  by_cases hz : P = 0
  · exact ⟨0,by simp [hz],by simp [hz]⟩
  obtain ⟨w,hw⟩ := shift_dvd a n P h
  exact ⟨w,natDegree_le_of_dvd ⟨_,hw.trans (mul_comm _ _)⟩ hz,hw⟩

theorem divide_selected {c : ℕ → ℝ[X]} (h : Selector m K L c)
    (hK : 0 < K) (hm : 2*K ≤ m) {a : ℕ} (hs : s < L) (ha : s < a) (hk : a ≤ K) :
    ∃ w : ℝ[X], w.natDegree ≤ K + (c s).natDegree ∧
    (∀ t : ℝ, (BinPoly (K-a)).eval (t-a) * w.eval t =
      (m.choose K : ℝ) * (SelectP m K).eval t * (c s).eval t) ∧
    (∀ t : ℕ, a ≤ t → ((t-a).choose (K-a) : ℝ) * w.eval (t:ℝ) =
      (m.choose K : ℝ) * (SelectP m K).eval (t:ℝ) * (c s).eval (t:ℝ)) ∧
    ∀ t : ℝ, K ≤ t → t ≤ m →
      0 ≤ w.eval t ∧ |w.eval t| ≤ 2 * Real.exp (-19 * K * ScaleLog m K) := by
  let P : ℝ[X] := C (m.choose K : ℝ) * SelectP m K * c s
  have hz (i : ℕ) (hi : i < K-a) : P.eval ((a:ℝ)+i) = 0 := by
    rw [← Nat.cast_add]
    have he := h.exact_low s hs (a+i) (by omega) (by omega)
    rw [ite_eq_right (by omega : a+i ≠ s)] at he
    simp only [P,eval_mul,he,mul_zero]
  obtain ⟨w,hd,hw⟩ := shift_quot a (K-a) P hz
  have he (t : ℝ) : (BinPoly (K-a)).eval (t-a) * w.eval t =
      (m.choose K : ℝ) * (SelectP m K).eval t * (c s).eval t := by
    rw [← shift_eval,← eval_mul,← hw]
    simp only [P,eval_mul,eval_C]
  refine ⟨w,hd.trans (natDegree_mul_le.trans (Nat.add_le_add_right
    (natDegree_mul_le.trans (by simpa only [natDegree_C,zero_add] using (select_degree m K).2)) _)),
    he,?_,?_⟩
  · intro t ht
    rw [← bin_nat,Nat.cast_sub ht,he]
  intro t ht htm
  have hl : 0 ≤ t := le_trans (Nat.cast_nonneg K) ht
  have hh : 1 ≤ (BinPoly (K-a)).eval (t-a) :=
    bin_one_le _ (by rw [Nat.cast_sub hk]; linarith)
  obtain ⟨_,hpos,hcap⟩ := select_bound hm hl htm
  have hs' : (s:ℝ) ≤ t := le_trans (by exact_mod_cast ha.le.trans hk) ht
  have hc := h.pos s hs.le t hs' htm
  have hn : 0 ≤ w.eval t := nonneg_of_mul_nonneg_right
    (by rw [he]; positivity) (by linarith : 0 < (BinPoly (K-a)).eval (t-a))
  refine ⟨hn,?_⟩
  rw [abs_of_nonneg hn]
  calc
    _ ≤ (BinPoly (K-a)).eval (t-a) * w.eval t := le_mul_of_one_le_left hn hh
    _ = _ := he t
    _ ≤ exp (K * ScaleLog m K) * 2 * exp (-20 * K * ScaleLog m K) :=
      mul_le_mul (mul_le_mul (choose_cap hK (by omega)) hcap hpos (exp_pos _).le)
        (h.tail s hs t ht htm) hc (by positivity)
    _ = _ := by rw [mul_comm _ (2:ℝ),mul_assoc,← exp_add]; congr 2; ring

end ChebyshevSelector
