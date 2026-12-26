import QuantumSpectral.QuantNet

/-! Greedy packing with a scalar height. At each step the center has almost
maximal height among uncovered points. The height coordinate does not
contribute to the exponent. -/
namespace QuantumSpectral
open Module Set Filter
open scoped Topology

private theorem quantize_radius (d : ℕ) {R : ℝ} (hR : 0 < R) {r : ℝ} (hr : 0 < r) :
    ∃ q : ℝ, 0 < q ∧ q < r ∧ ∀ n : ℕ, (n:ℝ) ≤ (1+2*R/q)^d → (n:ℝ) ≤ (1+2*R/r)^d := by
  let f (s : ℝ) := (1+2*R/s)^d
  let b := ⌊f r⌋₊
  have cont : ContinuousAt f r := by unfold f; fun_prop (disch := exact hr.ne')
  have small : ∀ᶠ q in 𝓝[<] r, f q < (b:ℝ)+1 :=
    cont.continuousWithinAt.tendsto.eventually_lt_const (Nat.lt_floor_add_one _)
  have pos : ∀ᶠ q in 𝓝[<] r, 0 < q := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hr)
  have lt : ∀ᶠ q in 𝓝[<] r, q < r := self_mem_nhdsWithin
  obtain ⟨q,hq,below,h⟩ := (pos.and (lt.and small)).exists
  refine ⟨q,hq,below,fun n hn => ?_⟩
  have k : n < b+1 := by exact_mod_cast (lt_of_le_of_lt hn h)
  have nn : 0 ≤ f r := by
    unfold f
    positivity
  exact (Nat.cast_le.mpr (Nat.le_of_lt_succ k)).trans (Nat.floor_le nn)

theorem height_net {K E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (F : K → E) (g : K → ℝ) (hg : BddAbove (range g))
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (hu : ∀ i, ‖F i‖ ≤ R) :
    ∃ s : Finset K, (s.card : ℝ) ≤ (1 + 2 * R / r)^finrank ℝ E ∧
      ∀ y, ∃ x ∈ s, ‖F y - F x‖ + (g y - g x) ≤ r := by
  classical
  obtain ⟨q,hq,lt,round⟩ := quantize_radius (finrank ℝ E) hR hr
  let sep (s : Finset K) := ∀ x ∈ s, ∀ y ∈ s, x ≠ y → q < ‖F x - F y‖
  let off (s : Finset K) (y : K) := ∀ x ∈ s, r < ‖F y - F x‖ + (g y - g x)
  let high (s : Finset K) := ∀ x ∈ s, ∀ y, off s y → g y - g x < r-q
  have cap (s) (hs : sep s) : (s.card : ℝ) ≤ (1 + 2 * R / r)^finrank ℝ E := by
    let e : Fin s.card ≃ ↥s := s.equivFin.symm
    apply round
    apply packing_estimate hR hq (fun i => F (e i)) (fun i => hu _)
    intro i j ne
    exact hs _ (e i).property _ (e j).property fun he => ne (e.injective (Subtype.ext he))
  by_contra! bad
  have many (n : ℕ) : ∃ s : Finset K, s.card = n ∧ sep s ∧ high s := by
    induction n with
    | zero => exact ⟨∅, rfl, by simp [sep], by simp [high]⟩
    | succ n ih =>
      obtain ⟨s,card,hs,h⟩ := ih
      obtain ⟨z,hz⟩ := bad s (cap s hs)
      let B := g '' {y | off s y}
      have ne : B.Nonempty := ⟨g z,z,hz,rfl⟩
      have bd : BddAbove B := hg.mono (image_subset_range _ _)
      obtain ⟨_,⟨x,hx,rfl⟩,top⟩ := exists_lt_of_lt_csSup ne
        (show sSup B - (r-q) < sSup B from sub_lt_self _ (sub_pos.mpr lt))
      change off s x at hx
      have new : x ∉ s := by
        intro hxs
        have h0 := hx x hxs
        simp only [sub_self,norm_zero,add_zero] at h0
        exact hr.not_gt h0
      have gap (j) (hj : j ∈ s) : q < ‖F x - F j‖ := by
        linarith only [hx j hj, h j hj x hx]
      refine ⟨insert x s, by rw [Finset.card_insert_of_notMem new, card], ?_, ?_⟩
      · intro i hi j hj ij
        rcases Finset.mem_insert.mp hi with rfl|hi'
        · exact gap _ ((Finset.mem_insert.mp hj).resolve_left (Ne.symm ij))
        rcases Finset.mem_insert.mp hj with rfl|hj'
        · rw [norm_sub_rev]
          exact gap _ hi'
        exact hs _ hi' _ hj' ij
      · intro i hi y hy
        have old : off s y := fun j hj => hy _ (Finset.mem_insert_of_mem hj)
        rcases Finset.mem_insert.mp hi with eq|hi'
        · subst i
          have le := le_csSup bd (show g y ∈ B from ⟨y,old,rfl⟩)
          linarith only [le, top]
        exact h i hi' y old
  obtain ⟨n,hn⟩ := exists_nat_gt ((1 + 2 * R / r)^finrank ℝ E)
  obtain ⟨s,card,hs,_⟩ := many n
  exact hn.not_ge (by rw [← card]; exact cap s hs)

end QuantumSpectral
