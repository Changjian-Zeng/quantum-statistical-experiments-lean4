import QuantumSpectral.UniformFusion
import QuantumSpectral.UniformMax
import QuantumSpectral.UniformFormula
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology Matrix.Norms.Frobenius
variable {m : ℕ} {S R : Set (Space m)} {d r t c : ℝ}

variable (ks : IsCompact S) (kr : IsCompact R) (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef)
    (cs : ∀ X ∈ S, ∀ Y ∈ S, X * Y = Y * X)
    (cr : ∀ X ∈ R, ∀ Y ∈ R, X * Y = Y * X)
include ks kr ns nr hs hr cs cr


/-- One pair, chosen after fixing both weights but before the block length,
attains the root of the full minimax testing problem. -/
theorem uniform_root (d r : ℝ) :
    ∃ v : ↥S → ↥R → ℝ,
      (∀ x y, Tendsto (fun n : ℕ =>
        (blockLoss {x.val} {y.val} d r n)^(1/(n:ℝ))) atTop (𝓝 (v x y))) ∧
      Tendsto (fun n : ℕ => (blockLoss S R d r n)^(1/(n:ℝ))) atTop (𝓝 (⨆ x, ⨆ y, v x y)) ∧
      (∃ x y, (⨆ a, ⨆ b, v a b) = v x y) ∧
      ∀ n : ℕ, 0 < n → blockLoss S R d r n ≤
        32 * ((n:ℝ)+1)^(2*m) * (⨆ x, ⨆ y, v x y)^n := by
  choose v hv hl hu using fun (x : S) (y : R) =>
    uniform_pair (hs _ x.property) (hr _ y.property) d r
  have cut (n : ℕ) (hn : 0 < n) :
      ∃ x y, blockLoss S R d r n ≤ 32 * ((n:ℝ)+1)^(2*m) * (v x y)^n := by
    obtain ⟨x,y,h⟩ := uniform_representative ks kr ns nr hs hr cs cr d r n
    refine ⟨x,y,h.trans ?_⟩
    calc
      _ ≤ 8 * ((n:ℝ)+1)^(2*m) * (4 * (v x y)^n) :=
        mul_le_mul_of_nonneg_left (hu x y n hn) (by positivity)
      _ = _ := by ring
  refine ⟨v,hl,uniform_polynomial_limit_psd ks kr ns nr hs hr d r v hv hl
    (show (0:ℝ) ≤ 32 by norm_num) (2*m) cut,
    uniform_max_psd ks kr ns nr hs hr d r v hl,fun n hn => ?_⟩
  obtain ⟨x,y,h⟩ := cut n hn
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hv x y)
    (pair_root_le_sup_psd ks kr ns nr hs hr d r v hl x y) n) (by positivity))

theorem uniform_hardest (d r : ℝ) :
    ∃ x : S, ∃ y : R, ∃ u : ℝ,
      Tendsto (fun n : ℕ => (blockLoss {x.val} {y.val} d r n)^(1/(n:ℝ))) atTop (𝓝 u) ∧
      Tendsto (fun n : ℕ => (blockLoss S R d r n)^(1/(n:ℝ))) atTop (𝓝 u) ∧
      ∀ n : ℕ, 0 < n → blockLoss S R d r n ≤ 32 * ((n:ℝ)+1)^(2*m) * u^n := by
  obtain ⟨v,hl,h,⟨x,y,e⟩,up⟩ := uniform_root ks kr ns nr hs hr cs cr d r
  rw [e] at h up
  exact ⟨x,y,v x y,hl x y,h,up⟩

omit ks kr ns nr hs hr cs cr in
theorem compact_commuting_formula {I J : Type} [Nonempty I] [Nonempty J]
    {X : I → Space m} {Y : J → Space m} (kx : IsCompact (range X)) (ky : IsCompact (range Y))
    (hx : ∀ i, (X i).PosSemidef) (hy : ∀ j, (Y j).PosSemidef)
    (cx : ∀ i j, X i * X j = X j * X i) (cy : ∀ i j, Y i * Y j = Y j * Y i)
    (o : Bool) (r : ℝ) :
    compactRate X Y o r = ⨅ i, ⨅ j, hoeffding (X i) (Y j) r := by
  refine uniform_formula kx ky hx hy (fun d t => ?_) o r
  obtain ⟨⟨_,i,rfl⟩,⟨_,j,rfl⟩,u,h,k,_⟩ := uniform_hardest kx ky
    (range_nonempty X) (range_nonempty Y) (forall_mem_range.mpr hx) (forall_mem_range.mpr hy)
    (by rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩; exact cx a b)
    (by rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩; exact cy a b) d t
  exact ⟨i,j,u,h,k⟩

end QuantumSpectral

#print axioms QuantumSpectral.uniform_root
#print axioms QuantumSpectral.uniform_hardest
#print axioms QuantumSpectral.compact_commuting_formula
