import QuantumSpectral.UniformExact
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology Matrix.Norms.Frobenius
variable {m : ℕ} {S R : Set (Space m)} {d r t c : ℝ}

variable {I J : Type} [Nonempty I] [Nonempty J]
  {X : I → Space m} {Y : J → Space m}
  (kx : IsCompact (range X)) (ky : IsCompact (range Y))
  (hx : ∀ i, (X i).PosSemidef) (hy : ∀ j, (Y j).PosSemidef)
include kx ky hx hy

/-- Equality for every weight, rather than at a single threshold, is
equivalent to root attainment by a fixed physical pair at every tilt.
There is no commutation hypothesis in this criterion. -/
theorem uniform_hardest_iff :
    (∀ o r, compactRate X Y o r = ⨅ i, ⨅ j, hoeffding (X i) (Y j) r) ↔
    ∀ d r : ℝ, ∃ i j, ∃ v : ℝ,
      Tendsto (fun n : ℕ => (blockLoss {X i} {Y j} d r n)^(1/(n:ℝ))) atTop (𝓝 v) ∧
      Tendsto (fun n : ℕ => (blockLoss (range X) (range Y) d r n)^(1/(n:ℝ))) atTop (𝓝 v) := by
  refine ⟨fun eq d r => ?_, uniform_formula kx ky hx hy⟩
  have roots := (all_rates_iff_all_roots kx ky hx hy).mp
    (fun s => (eq false s).trans (eq true s).symm)
  obtain ⟨u,hu⟩ := roots d r
  have sx := range_nonempty X
  have sy := range_nonempty Y
  have ax := forall_mem_range.mpr hx
  have ay := forall_mem_range.mpr hy
  choose w h0 hw using fun (a : range X) (b : range Y) =>
    pair_root_exists (ax _ a.property) (ay _ b.property) d r
  obtain ⟨a,b,hm⟩ := uniform_max_psd kx ky sx sy ax ay d r w hw
  have le : w a b ≤ u := le_of_tendsto_of_tendsto (hw a b) hu
    (Eventually.of_forall (blockRoot_pair_le_psd kx ky sx sy ax ay d r a b))
  have e : u = w a b := by
    refine le_antisymm (le_of_not_gt ?_) le
    intro lt
    obtain ⟨q,hq,hq'⟩ := exists_between lt
    have pq := (h0 a b).trans_lt hq
    apply hq'.not_ge
    apply le_of_lt
    rw [family_limit_lt_iff kx ky hx hy d r hu pq, eq]
    obtain ⟨i,j,hmn⟩ := hoeffding_minimum kx ky hx hy (r + -Real.log q)
    rw [hmn]
    let x : range X := ⟨X i, mem_range_self _⟩
    let y : range Y := ⟨Y j, mem_range_self _⟩
    have h : w x y < q := (pair_root_le_sup_psd kx ky sx sy ax ay d r w hw x y).trans_lt
      (hm.trans_lt hq)
    have p := (family_limit_lt_iff (X := fun _ : Unit => X i) (Y := fun _ : Unit => Y j)
      (by simp) (by simp) (fun _ => hx i) (fun _ => hy j) d r
      (v := w x y) (by simpa only [range_const] using hw x y) pq).mp h
    rw [compact_finite] at p
    change (↑(d + -Real.log q) : EReal) <
      pairRate (matTensorPow (X i)) (matTensorPow (Y j)) false (r + -Real.log q) at p
    rwa [pair_formula (hx i) (hy j)] at p
  obtain ⟨i,hi⟩ := a.property
  obtain ⟨j,hj⟩ := b.property
  refine ⟨i,j,u,?_,hu⟩
  rw [hi,hj,e]
  exact hw a b

end QuantumSpectral

#print axioms QuantumSpectral.uniform_hardest_iff
