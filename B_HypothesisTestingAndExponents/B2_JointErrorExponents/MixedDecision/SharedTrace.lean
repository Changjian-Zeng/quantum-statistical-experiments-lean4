import QuantumCutoff
import FoldedDecisions

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real Filter Topology
open scoped MatrixOrder ComplexOrder
variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I]
    {X : Fin 3 → Mat H} {p : Fin 3 → H → ℝ} {U : Mat H} {n : ℕ} {r : ℝ}

theorem shared_trace (c : Chart X p U) (gap : overlapGap p r)
    (Z : Mat (Fin n → H)) (le : ∀ i, (copies X n i - Z).PosSemidef) :
    Z.trace.re ≤ exp (-r*n) := by
  let W := tensorPowerMat U n
  obtain ⟨hl,hr,he⟩ := power_chart c n
  have b (i : Fin 3) (x : Fin n → H) :
      ((Wᴴ * Z * W) x x).re ≤ words p n i x := by
    have a := (le i).conjTranspose_mul_mul_same W
    have eq : Wᴴ * copies X n i * W = states (words p n) i := by
      rw [Matrix.mul_assoc,he i,← Matrix.mul_assoc,hl,Matrix.one_mul]
    rw [Matrix.mul_sub,Matrix.sub_mul,eq] at a
    have u := (Complex.nonneg_iff.mp (a.diag_nonneg (i := x))).1
    simpa [states,sub_nonneg] using u
  have z : (Wᴴ * Z * W).trace = Z.trace := by
    rw [Matrix.trace_mul_cycle,hr,Matrix.one_mul]
  rw [← z,Matrix.trace,Complex.re_sum]
  refine le_trans ?_ (triple_power c.positive gap n firstEdge 2)
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [diag_apply,commonPart,firstEdge,show ¬ ((2:Fin 3) = 0 ∨ (2:Fin 3) = 1) by decide,ite_false]
  exact le_min (le_min (b 0 x) (b 1 x)) (b 2 x)

variable {d : ℕ} {Y : I → Mat (Fin d)} {C : ℝ}

omit [Fintype I] in
theorem shared_recovery (F : WordFold d n)
    (Z : Mat (Fin F.size)) (s : Fin 3 → I)
    (le : ∀ i, (foldedRows F Y (s i) - Z).PosSemidef) :
    ∀ i, (copies (Y ∘ s) n i - F.backward.apply Z).PosSemidef := by
  intro i
  have a := F.backward.apply_posSemidef (le i)
  rw [F.backward.apply_sub,foldedRows,copies,F.inverse] at a
  exact a

theorem shared_margin (hf : ∀ i, IsFaithfulState (Y i)) (hd : Function.Injective Y)
    (hc : 0 < C) (hb : pairBound hf C) :
    ∃ r > C, ∀ s : Fin 3 → I, compatible Y s → ∀ (n : ℕ) (F : WordFold d n)
      (Z : Mat (Fin F.size)), (∀ i, (foldedRows F Y (s i) - Z).PosSemidef) →
      Z.trace.re ≤ exp (-r*n) := by
  classical
  suffices h : ∀ᶠ r in 𝓝 C, ∀ s : Fin 3 → I, compatible Y s → ∀ (n : ℕ) (F : WordFold d n)
      (Z : Mat (Fin F.size)), (∀ i, (foldedRows F Y (s i) - Z).PosSemidef) →
      Z.trace.re ≤ exp (-r*n) by
    exact ((show ∀ᶠ r in 𝓝[>] C, C < r from self_mem_nhdsWithin).and
      (h.filter_mono nhdsWithin_le_nhds)).exists
  rw [eventually_all]
  intro s
  by_cases h : compatible Y s
  · obtain ⟨v,T,c,t⟩ := compatible_bound hf hd hc hb s h
    obtain ⟨u,hu,g⟩ := strict_exponent c.positive c.distinct t
    filter_upwards [gt_mem_nhds hu] with r hr _ m F Z le
    have a := shared_trace c g _ (shared_recovery F Z s le)
    rw [F.backward.apply_trace] at a
    exact a.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hr.le) (Nat.cast_nonneg m)))
  exact Eventually.of_forall fun _ he => False.elim (h he)

end MultipleDecisions
