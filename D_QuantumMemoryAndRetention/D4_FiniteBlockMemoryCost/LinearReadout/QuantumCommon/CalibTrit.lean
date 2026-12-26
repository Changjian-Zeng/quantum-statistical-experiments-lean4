import QuantumCommon.CalibTritSource
import QuantumCommon.CalibTritTarget

/-! Every proper subexperiment avoids the obstructing pair.
Mixed tests use a point that is strictly positive in every coordinate. -/
noncomputable section
namespace QuantumCommon
open Matrix
open scoped ComplexOrder
variable {n : ℕ}

theorem trit_uniform_pos (hn : 0 < n) (j : Option (Fin n)) :
    ∃ a : ℝ, 0 < a ∧ tritForm (fun _ => 1) j = a := by
  cases j with
  | none =>
    refine ⟨2*n,by positivity,?_⟩
    simp [tritForm]
  | some j => exact ⟨1,one_pos,by simp [tritForm]⟩

def tritMixed (g : Bool → Option (Fin n)) : SharpOutput n → ℂ :=
  tritPoint (fun b => tritForm (fun _ => 1) (g (!b))) (fun _ => 1)

theorem trit_mixed_mem {g : Bool → Option (Fin n)} {i : SharpLabels n}
    (hi : i.2 = g i.1) : tritMixed g ∈ tritTarget n i := by
  apply trit_point_mem
  simp [hi]

theorem trit_mixed_pos (hn : 0 < n) (g : Bool → Option (Fin n)) (j : SharpOutput n) :
    ∃ a : ℝ, 0 < a ∧ tritMixed g j = a := by
  rcases j with _|(_|j)
  · exact trit_uniform_pos hn (g true)
  · exact trit_uniform_pos hn (g false)
  · exact ⟨1,one_pos,by simp [tritMixed,tritPoint]⟩

theorem trit_mixed_pair (hn : 0 < n) (g h : Bool → Option (Fin n)) :
    star (tritMixed g) ⬝ᵥ tritMixed h ≠ 0 := by
  choose x hx ex using trit_mixed_pos hn g
  choose y hy ey using trit_mixed_pos hn h
  have hpos : 0 < ∑ i, x i * y i :=
    Finset.sum_pos (fun i _ => mul_pos (hx i) (hy i)) Finset.univ_nonempty
  simpa only [dotProduct,Pi.star_apply,ex,ey,RCLike.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_ne_zero] using hpos.ne'

theorem trit_exposed (k : Option (Fin n)) :
    ∃ z : Fin n → ℂ, ∀ j, j ≠ k → tritForm z j = 1 := by
  cases k with
  | none =>
    refine ⟨fun _ => 1,?_⟩
    rintro (_|j) h
    · exact (h rfl).elim
    · rfl
  | some k =>
    let z : Fin n → ℂ := (fun _ => 1) + Pi.single k (1/2 - (n:ℂ))
    refine ⟨z,?_⟩
    rintro (_|j) h
    · simp [tritForm,z,Finset.sum_add_distrib]
    · have he : j ≠ k := fun e => h (congrArg some e)
      simp [tritForm,z,he]

theorem trit_proper_axis {S U : Set (SharpLabels n)} {b c : Bool}
    (hs : S ⊆ SharpSide n b) (hu : U ⊆ SharpSide n c)
    (he : S ≠ SharpSide n b) : SharpCross (tritTarget n) S U := by
  obtain ⟨⟨a,k⟩,ha,hk⟩ := Set.exists_of_ssubset
    (show S ⊂ SharpSide n b from ⟨hs,fun h => he (Set.Subset.antisymm hs h)⟩)
  change a = b at ha
  subst a
  obtain ⟨z,hz⟩ := trit_exposed k
  refine ⟨tritPoint (fun _ => 1) z, Pi.single (tritHead n c) 1,?_,
    fun i hi => trit_axis_mem (hu hi),?_⟩
  · intro i hi
    apply trit_point_mem
    have hn : i.2 ≠ k := by
      intro h
      exact hk ((Prod.ext (show i.1 = b from hs hi) h : i = (b,k)) ▸ hi)
    exact (hz i.2 hn).symm
  · rw [dotProduct_single_one,Pi.star_apply,trit_head_point,star_one]
    exact one_ne_zero

theorem trit_mixed_axis (hn : 0 < n) {g : Bool → Option (Fin n)}
    {S U : Set (SharpLabels n)} {b : Bool}
    (hs : ∀ i ∈ S, i.2 = g i.1) (hu : U ⊆ SharpSide n b) :
    SharpCross (tritTarget n) S U := by
  refine ⟨tritMixed g,Pi.single (tritHead n b) 1,
    fun i hi => trit_mixed_mem (hs i hi),fun i hi => trit_axis_mem (hu hi),?_⟩
  obtain ⟨_,ha,he⟩ := trit_mixed_pos hn g (tritHead n b)
  rw [dotProduct_single_one,Pi.star_apply,he,star_ne_zero,Complex.ofReal_ne_zero]
  exact ha.ne'

theorem trit_side_pair {S U : Set (SharpLabels n)} {b c : Bool}
    (hs : S ⊆ SharpSide n b) (hu : U ⊆ SharpSide n c) (hsmall : S ∪ U ≠ Set.univ) :
    SharpCross (tritTarget n) S U := by
  by_cases es : S = SharpSide n b
  · by_cases eu : U = SharpSide n c
    · have hbc : b = c := by
        by_contra he
        apply hsmall
        rw [es,eu]
        ext i
        cases b <;> cases c <;> cases hi : i.1 <;> simp_all [SharpSide]
      subst c
      let v : SharpOutput n → ℂ := Pi.single (tritHead n b) 1
      refine ⟨v,v,fun i hi => trit_axis_mem (hs hi),fun i hi => trit_axis_mem (hu hi),?_⟩
      rw [dotProduct_single_one,Pi.star_apply]
      simp [v]
    · exact sharp_cross_swap (trit_proper_axis hu hs eu)
  · exact trit_proper_axis hs hu es

theorem trit_small_cross (hn : 0 < n) {S U : Set (SharpLabels n)}
    (h : SharpCross (tritSource n) S U) (hsmall : S ∪ U ≠ Set.univ) :
    SharpCross (tritTarget n) S U := by
  obtain ⟨v,w,hv,hw,he⟩ := h
  rcases trit_source_cases hv (fun hh => he (by simp [hh])) with ⟨b,hb⟩ | ⟨g,hg⟩ <;>
    rcases trit_source_cases hw (fun hh => he (by simp [hh])) with ⟨c,hc⟩ | ⟨g',hg'⟩
  · exact trit_side_pair hb hc hsmall
  · exact sharp_cross_swap (trit_mixed_axis hn hg' hb)
  · exact trit_mixed_axis hn hg hc
  · exact ⟨tritMixed g,tritMixed g',fun i hi => trit_mixed_mem (hg i hi),
      fun i hi => trit_mixed_mem (hg' i hi),trit_mixed_pair hn g g'⟩

end QuantumCommon
