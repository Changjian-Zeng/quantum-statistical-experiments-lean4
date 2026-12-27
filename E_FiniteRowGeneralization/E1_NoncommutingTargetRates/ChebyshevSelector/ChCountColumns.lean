import ChCountEffect
import ChKrausSelected

namespace ChebyshevSelector
open Polynomial Real Finset

variable {D H : Type} [DecidableEq D] {s : Finset H} {J : Finset D}
  {d m K L g : ℕ} {c : ℕ → ℝ[X]} {w : ℕ → ℕ → ℝ[X]} {f : H → ℝ[X]} {b r η : ℝ}

structure CountColumns (J : Finset D) (s : Finset H) (b η : ℝ) (f : H → ℝ[X]) (d : ℕ) where
  n : CountIndex s → ℕ
  col : ∀ i, Fin (n i + 1) → Finset D → ℝ
  low : ∀ i j, Low d (col i j)
  off : ∀ i j U, ¬ J ⊆ U → col i j U = 0
  coeff : ∀ i U, ∑ j, (col i j U)^2 =
    if J ⊆ U then (CountPoly s b η f i).eval (U.card:ℝ) else 0
  first : ∀ i, col i 0 J = √((CountPoly s b η f i).eval (J.card:ℝ))
  rest : ∀ i (j : Fin (n i)), col i j.succ J = 0

theorem CountColumns.mix (h : CountColumns J s b η f d) (U : Finset D)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (E : V) (A : H → V) :
    (∑ i, ∑ j, (h.col i j U)^2 • CountEffect s b η E A i) =
    if J ⊆ U then CountMix s b η U.card f E A else 0 := by
  simp_rw [← sum_smul,h.coeff]
  by_cases hu : J ⊆ U
  · simp only [ite_eq_left hu]
    exact count_index_sum s _ _ _ f E A
  simp only [ite_eq_right hu,zero_smul,sum_const_zero]

theorem CountColumns.norm (h : CountColumns J s b η f d) (U : Finset D) :
    (∑ i, ∑ j, (h.col i j U)^2) = if J ⊆ U then 1 else 0 := by
  simp_rw [h.coeff]
  rw [sum_ite_irrel,← eval_finsetSum,count_index_norm,eval_one,sum_const_zero]

variable [Fintype D]

theorem CountConvex.columns (h : CountConvex s K m b η f) (hj : J.card = K)
    (hm : Fintype.card D = m) (hd : ∀ i ∈ s, (f i).natDegree ≤ d) :
    Nonempty (CountColumns J s b η f (K+d)) := by
  choose n col hl he hf hr ho using fun i => selected_columns J (CountPoly s b η f i)
    (by rw [hj,hm]; exact h.poly_pos i)
  refine ⟨n,col,?_,ho,he,hf,hr⟩
  intro i j
  exact (hl i j).mono (by rw [hj]; exact Nat.add_le_add_left (h.poly_degree hd i) K)

theorem CountFamily.columns (h : CountFamily m K L g c w) (hj : J.card = K)
    (hm : Fintype.card D = m) (hb : b ≤ K) (hr : r ≤ 1)
    (hd : ∀ s < L, (c s).natDegree ≤ d) :
    Nonempty (CountColumns J (countPairs J L g) b (exp (-r * K / 8))
      (fun x => w x.1.card x.2.card) (K+(K+d))) := by
  refine (h.convex hj hb hr).columns hj hm ?_
  intro x hx
  obtain ⟨_,_,hs,hq,hq'⟩ := count_mem.mp hx
  exact (h.degree _ hs _ hq hq').trans (Nat.add_le_add_left (hd _ hs) K)

end ChebyshevSelector
