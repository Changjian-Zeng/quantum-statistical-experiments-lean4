import Interval
noncomputable section
namespace SpectralPairs
open Filter Topology

def GeometricSum (f : ℕ → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (b : I → ℝ) (c : I → ℂ), (∀ i, 0 < b i) ∧
    ∀ j, f j = ∑ i, c i * (b i : ℂ)^j

variable {f g : ℕ → ℂ}

theorem GeometricSum.const (a : ℂ) : GeometricSum (fun _ => a) :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ => a, fun _ => one_pos, by simp⟩

theorem GeometricSum.power {a : ℝ} (h : 0 < a) : GeometricSum (fun j => (a : ℂ)^j) :=
  ⟨Unit, inferInstance, fun _ => a, fun _ => 1, fun _ => h, by simp⟩

theorem GeometricSum.shift {a : ℝ} (h : 0 < a) : GeometricSum (fun j => (a : ℂ)^(j+1)) :=
  ⟨Unit, inferInstance, fun _ => a, fun _ => a, fun _ => h, by simp [pow_succ']⟩

theorem GeometricSum.add (h : GeometricSum f) (k : GeometricSum g) :
    GeometricSum (fun j => f j + g j) := by
  obtain ⟨I,_,b,c,hb,hf⟩ := h
  obtain ⟨J,_,x,y,hx,hg⟩ := k
  refine ⟨I ⊕ J, inferInstance, Sum.elim b x, Sum.elim c y, ?_, ?_⟩
  · rintro (i | i)
    · exact hb i
    · exact hx i
  · intro j
    dsimp only
    rw [hf, hg, Fintype.sum_sum_type]
    rfl

theorem GeometricSum.mul (h : GeometricSum f) (k : GeometricSum g) :
    GeometricSum (fun j => f j * g j) := by
  obtain ⟨I,_,b,c,hb,hf⟩ := h
  obtain ⟨J,_,x,y,hx,hg⟩ := k
  refine ⟨I × J, inferInstance, fun i => b i.1 * x i.2, fun i => c i.1 * y i.2,
    fun i => mul_pos (hb _) (hx _), ?_⟩
  intro j
  dsimp only
  rw [hf, hg, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.ofReal_mul, mul_pow]
  ring

theorem GeometricSum.sub (h : GeometricSum f) (k : GeometricSum g) :
    GeometricSum (fun j => f j - g j) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using h.add ((GeometricSum.const (-1)).mul k)

theorem GeometricSum.pow (h : GeometricSum f) (n : ℕ) :
    GeometricSum (fun j => f j ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using GeometricSum.const 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem finite_geometric_test (s : Finset ℝ) (c : ℝ → ℂ) (hp : ∀ a ∈ s, 0 < a)
    (hn : ∀ a ∈ s, c a ≠ 0) (hs : s.Nonempty) :
    ∀ᶠ j : ℕ in atTop, ∑ a ∈ s, c a * (a : ℂ)^j ≠ 0 := by
  obtain ⟨t,ht,hm⟩ := s.exists_max_image id hs
  have p := hp t ht
  have lim : Tendsto (fun j : ℕ => ∑ a ∈ s.erase t, c a * (((a/t)^j : ℝ) : ℂ))
      atTop (𝓝 (∑ _a ∈ s.erase t, (0 : ℂ))) := by
    apply tendsto_finsetSum
    intro a ha
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp ha
    have l := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (hp a mem).le p.le)
      ((div_lt_one p).mpr (lt_of_le_of_ne (hm _ mem) ne))
    simpa using ((Complex.continuous_ofReal.tendsto 0).comp l).const_mul (c a)
  simp only [Finset.sum_const_zero] at lim
  have ne := (lim.add_const (c t)).eventually_ne (show 0 + c t ≠ 0 by simpa using hn _ ht)
  filter_upwards [ne] with j hj
  intro e
  apply hj
  have nz := pow_ne_zero j (Complex.ofReal_ne_zero.mpr p.ne')
  have a := congrArg (fun z => z / (t : ℂ)^j) e
  simp only [Finset.sum_div, zero_div] at a
  rw [← Finset.sum_erase_add _ _ ht, mul_div_cancel_right₀ _ nz] at a
  simpa only [Complex.ofReal_pow, Complex.ofReal_div, div_pow, mul_div_assoc] using a

theorem GeometricSum.eventual (h : GeometricSum f) {j : ℕ} (hj : f j ≠ 0) :
    ∀ᶠ m in atTop, f m ≠ 0 := by
  obtain ⟨I,_,b,c,hb,hf⟩ := h
  let g (a : ℝ) := ∑ i with b i = a, c i
  let s := (Finset.univ.image b).filter (fun a => g a ≠ 0)
  have main (m) : f m = ∑ a ∈ s, g a * (a : ℂ)^m := by
    rw [hf]
    unfold s
    rw [Finset.sum_filter_of_ne (by intro a _ ha; exact left_ne_zero_of_mul ha)]
    rw [← Finset.sum_fiberwise_of_maps_to (g := b) (t := Finset.univ.image b)
      (fun i hi => Finset.mem_image_of_mem _ hi)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show g a = _ from rfl, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])
  have hs : s.Nonempty := by
    by_contra! h0
    simp [main j,h0] at hj
  have hp (a) (ha : a ∈ s) : 0 < a := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha).1
    exact hb i
  simp_rw [main]
  exact finite_geometric_test s g hp (fun _ ha => (Finset.mem_filter.mp ha).2) hs

end SpectralPairs
