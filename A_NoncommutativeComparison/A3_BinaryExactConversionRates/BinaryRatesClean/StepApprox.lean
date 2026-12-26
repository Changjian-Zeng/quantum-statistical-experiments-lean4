import ArcApprox
import JointPhase

noncomputable section
namespace CircleRead
open MeasureTheory SphereMoments Set
open scoped symmDiff

theorem step_approx {L : Type} [Fintype L] [Nonempty L] (k : PhaseLabel L)
    (ε : ℝ) (e : 0 < ε) : ∃ j, Steps j ∧ gapMass j k < ε := by
  classical
  let _ := directions_prob Unit
  have c : 0 < (Fintype.card L : ℝ) := by exact_mod_cast Fintype.card_pos
  choose t mt pt ht using fun l => arc_approx (k.meas l) _ (div_pos e c)
  let S := fun w : Unit → ℂ => {l | w ∈ t l}
  let F := Function.invFun (fun l : L => ({l} : Set L))
  have fs (l : L) : F {l} = l :=
    Function.leftInverse_invFun (show Function.Injective (fun i : L => ({i} : Set L))
      from fun i j h => by simpa using h) l
  have ms (a : Set L) : MeasurableSet {w | S w = a} := by
    have eq : {w | S w = a} = ⋂ l, {w | w ∈ t l ↔ l ∈ a} := by
      ext w
      simp only [mem_ofPred_eq, mem_iInter]
      exact Set.ext_iff
    rw [eq]
    apply MeasurableSet.iInter
    intro l
    by_cases h : l ∈ a
    · simpa [h] using mt l
    · simpa [h, Set.compl_def] using (mt l).compl
  have mj (l : L) : MeasurableSet {w | F (S w) = l} := by
    have eq : {w | F (S w) = l} = ⋃ a : Set L, ⋃ (_ : F a = l), {w | S w = a} := by
      ext w
      simp only [mem_ofPred_eq, mem_iUnion]
      exact ⟨fun h => ⟨S w, h, rfl⟩, fun ⟨a, h, p⟩ => p.symm ▸ h⟩
    rw [eq]
    exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ => ms a
  let j : PhaseLabel L := ⟨fun w => F (S w), mj⟩
  refine ⟨j, ?_, ?_⟩
  · unfold Pieces at pt
    choose a pa using pt
    intro l
    refine ⟨Finset.univ.biUnion a, fun w v p => ?_⟩
    have eq : S w = S v := Set.ext fun i => pa i w v fun r h =>
      p r (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩)
    change F (S w) = l ↔ F (S v) = l
    rw [eq]
  let E := fun l => {w | k.pick w = l} ∆ t l
  have sub : {w | j.pick w ≠ k.pick w} ⊆ ⋃ l, E l := by
    intro w hw
    by_contra h
    have eq : S w = {k.pick w} := by
      ext l
      have p : w ∉ E l := fun u => h (mem_iUnion.mpr ⟨l, u⟩)
      simp only [E, mem_symmDiff, mem_ofPred_eq] at p
      change w ∈ t l ↔ l = k.pick w
      rw [eq_comm]
      tauto
    exact hw ((congrArg F eq).trans (fs (k.pick w)))
  calc
    gapMass j k ≤ (directions Unit).real (⋃ l, E l) := measureReal_mono sub
    _ ≤ ∑ l, (directions Unit).real (E l) := measureReal_iUnion_fintype_le E
    _ < ∑ _l : L, ε / (Fintype.card L : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun l _ => ht l
    _ = ε := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ c.ne']

end CircleRead
#print axioms CircleRead.step_approx
