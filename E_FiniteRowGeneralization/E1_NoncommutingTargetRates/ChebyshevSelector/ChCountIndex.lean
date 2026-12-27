import ChCountFinal

namespace ChebyshevSelector
open Polynomial Finset Real

variable {D V : Type*} [AddCommGroup V] [Module ℝ V] {s : Finset D}
  {K m d : ℕ} {w : D → ℝ[X]} {b η : ℝ}

abbrev CountIndex {D : Type*} (s : Finset D) := Unit ⊕ (↥s × Bool)

scoped notation "CountPoly" => (fun {D : Type _} (s : Finset D) (b η : ℝ)
    (w : D → ℝ[X]) => (Sum.elim (fun _ : Unit => CountRest (Finset.card s))
    (fun i : ↥s × Bool => ite (Prod.snd i = true)
      (CountPlus (Finset.card s) b η (w (Subtype.val (Prod.fst i))))
      (CountMinus (Finset.card s) b η (w (Subtype.val (Prod.fst i)))))))

scoped notation "CountEffect" => (fun {D : Type _} {V : Type _} [AddCommGroup V] [Module ℝ V]
    (s : Finset D) (b η : ℝ) (E : V) (A : D → V) =>
    (Sum.elim (fun _ : Unit => E) (fun i : ↥s × Bool =>
      ite (Prod.snd i = true)
        (E + η • (Real.exp b)⁻¹ • A (Subtype.val (Prod.fst i)))
        (E - η • (Real.exp b)⁻¹ • A (Subtype.val (Prod.fst i))))))

theorem count_index_sum (s : Finset D) (b η t : ℝ) (w : D → ℝ[X]) (E : V) (A : D → V) :
    (∑ i : CountIndex s, (CountPoly s b η w i).eval t • CountEffect s b η E A i) =
      CountMix s b η t w E A := by
  rw [Fintype.sum_sum_type,Fintype.sum_unique,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,Sum.elim_inl,Sum.elim_inr,ite_true,Bool.false_eq_true,ite_false]
  congr 1
  symm
  apply sum_subtype s (fun _ => Iff.rfl)

theorem CountConvex.poly_pos (h : CountConvex s K m b η w) (i : CountIndex s) :
    ∀ t ∈ Set.Icc (K:ℝ) m, 0 ≤ (CountPoly s b η w i).eval t := by
  rcases i with _ | ⟨i,_|_⟩
  · exact fun t _ => h.rest t
  · exact fun t ht => (h.pos i i.property t ht).2
  exact fun t ht => (h.pos i i.property t ht).1

theorem CountConvex.poly_degree (h : CountConvex s K m b η w)
    (hd : ∀ j ∈ s, (w j).natDegree ≤ d) (i : CountIndex s) :
    (CountPoly s b η w i).natDegree ≤ d := by
  rcases i with _ | ⟨i,_|_⟩
  · by_cases he : s.card = 0 <;> simp [he]
  · exact (h.deg i i.property).2.trans (hd i i.property)
  exact (h.deg i i.property).1.trans (hd i i.property)

theorem count_index_norm (s : Finset D) (b η : ℝ) (w : D → ℝ[X]) :
    ∑ i : CountIndex s, CountPoly s b η w i = 1 := by
  rw [Fintype.sum_sum_type,Fintype.sum_unique,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,Sum.elim_inl,Sum.elim_inr,ite_true,Bool.false_eq_true,ite_false]
  refine Eq.trans ?_ (count_weights s b η w)
  congr 1
  symm
  apply sum_subtype s (fun _ => Iff.rfl)

end ChebyshevSelector
