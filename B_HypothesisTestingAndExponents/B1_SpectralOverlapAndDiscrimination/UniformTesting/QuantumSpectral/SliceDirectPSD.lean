import QuantumSpectral.SliceBridgePSD
import QuantumSpectral.CompactRate

/-! Strict lower-limit operational cuts for compact positive semidefinite families.
No normalization, inverse, or limit of the block-loss roots is assumed. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

private theorem prefix_envelope {L : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, L n ≤ 2*c^(2*n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, L n ≤ C*c^(2*n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let f (n : ℕ) := L n/c^(2*n)
  obtain ⟨M,hm⟩ := ((Set.finite_Iic N).image f).bddAbove
  refine ⟨max 2 M,by positivity,fun n => ?_⟩
  rcases le_total N n with h₁|h₁
  · exact (hN n h₁).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (div_le_iff₀ (pow_pos hc _)).mp
      ((hm (show f n ∈ f '' Set.Iic N from ⟨n,h₁,rfl⟩)).trans (le_max_right _ _))

variable {I J : Type} [Nonempty I] [Nonempty J]
  {X : I → Space m} {Y : J → Space m}
  (kx : IsCompact (range X)) (ky : IsCompact (range Y))
  (hx : ∀ i, (X i).PosSemidef) (hy : ∀ j, (Y j).PosSemidef)

include kx ky hx hy

theorem direct_loss_psd (d r : ℝ) :
    (d:EReal) < compactRate X Y false r ↔
      ∃ c : ℝ, 0 < c ∧ c < 1 ∧ LossBound (range X) (range Y) d r c := by
  rw [compact_lt kx ky false d r]
  have hs : ∀ H ∈ range X, H.PosSemidef := forall_mem_range.mpr hx
  have hr : ∀ G ∈ range Y, G.PosSemidef := forall_mem_range.mpr hy
  have ps (n : ℕ) : IsPositiveFamily (blockRows (range X) d n) := by
    rw [← left_root_psd _ hs]
    exact positive_left _ n
  have pr (n : ℕ) : IsPositiveFamily (blockRows (range Y) r n) := by
    rw [← right_root_psd _ hr]
    exact positive_right _ n
  constructor
  · intro h
    obtain ⟨ε,he,ok⟩ := scaled_rows X Y h
    have lo := Real.exp_pos (-ε/2)
    have hi : Real.exp (-ε/2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have est : ∀ᶠ n : ℕ in atTop,
        blockLoss (range X) (range Y) d r n ≤ 2 * Real.exp (-ε/2)^(2*n) := by
      change ∀ᶠ n : ℕ in atTop, Allows (blockRows (range X) d n)
        (blockRows (range Y) r n) (2 * scale (-ε) n) at ok
      filter_upwards [ok] with n hn
      rw [pow_mul,pow_two,← Real.exp_add,add_halves,← Real.exp_nat_mul]
      exact Allows.loss_le (ps n) (pr n) ((range_nonempty X).image _)
        ((range_nonempty Y).image _) hn
    obtain ⟨C,hC,all⟩ := prefix_envelope lo est
    exact ⟨_,lo,hi,C,hC,0,fun n _ => by simpa using all n⟩
  · rintro ⟨c,hc,lt,C,_,k,bound⟩
    have sq : c^2 < 1 := by nlinarith
    obtain ⟨ε,he,small⟩ := absorb_powers (pow_pos hc 2) sq k C
    have ev : ∀ᶠ n : ℕ in atTop, scale ε n * blockLoss (range X) (range Y) d r n ≤ 1 := by
      filter_upwards [small,eventually_gt_atTop (0 : ℕ)] with n hn hp
      rw [← pow_mul] at hn
      exact (mul_le_mul_of_nonneg_left (bound n hp) (scale_pos ε n).le).trans hn
    have test := block_optimal_psd kx ky (range_nonempty X) (range_nonempty Y) hs hr d r
    unfold Allows at test
    choose T ht hb using test
    obtain ⟨i₀⟩ := ‹Nonempty I›
    obtain ⟨j₀⟩ := ‹Nonempty J›
    have left (n : ℕ) (i : I) : (scale d n : ℂ) • repeated X n i ∈ blockRows (range X) d n :=
      ⟨_, ⟨i,rfl⟩, rfl⟩
    have right (n : ℕ) (j : J) : (scale r n : ℂ) • repeated Y n j ∈ blockRows (range Y) r n :=
      ⟨_, ⟨j,rfl⟩, rfl⟩
    refine ⟨T,ht,ε+d,lt_add_of_pos_left _ he,ε+r,lt_add_of_pos_left _ he,?_,?_⟩
    · refine ev.mono ?_
      intro n hn i
      have l := (le_add_of_nonneg_right (trace_pair (pr n _ (right n j₀)) (ht n).1)).trans
        (hb n _ (left n i) _ (right n j₀))
      simp only [Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at l
      rw [scale_plus,mul_assoc]
      exact (mul_le_mul_of_nonneg_left l (scale_pos ε n).le).trans hn
    · refine ev.mono ?_
      intro n hn j
      have l := (le_add_of_nonneg_left (trace_pair (ps n _ (left n i₀)) (ht n).2)).trans
        (hb n _ (left n i₀) _ (right n j))
      simp only [Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at l
      rw [scale_plus,mul_assoc]
      exact (mul_le_mul_of_nonneg_left l (scale_pos ε n).le).trans hn

theorem direct_uniform_psd (d r : ℝ) :
    (d:EReal) < compactRate X Y false r ↔
      ∃ c : ℝ, 0 < c ∧ c < 1 ∧ UniformSliceCost (leftDomain (rootAt d '' range X))
        (rightDomain (rootAt r '' range Y)) c := by
  rw [direct_loss_psd kx ky hx hy]
  exact exists_congr fun _ => and_congr_right fun hc => and_congr_right fun _ =>
    (slice_equivalences_psd kx ky (range_nonempty X) (range_nonempty Y)
      (forall_mem_range.mpr hx) (forall_mem_range.mpr hy) d r hc).1

theorem direct_single_psd (d r : ℝ) :
    (d:EReal) < compactRate X Y false r ↔
      ∃ c : ℝ, 0 < c ∧ c < 1 ∧ SingleSliceCost (leftDomain (rootAt d '' range X))
        (rightDomain (rootAt r '' range Y)) c := by
  rw [direct_loss_psd kx ky hx hy]
  exact exists_congr fun _ => and_congr_right fun hc => and_congr_right fun _ =>
    (slice_equivalences_psd kx ky (range_nonempty X) (range_nonempty Y)
      (forall_mem_range.mpr hx) (forall_mem_range.mpr hy) d r hc).2

end QuantumSpectral

#print axioms QuantumSpectral.direct_loss_psd
#print axioms QuantumSpectral.direct_uniform_psd
#print axioms QuantumSpectral.direct_single_psd
