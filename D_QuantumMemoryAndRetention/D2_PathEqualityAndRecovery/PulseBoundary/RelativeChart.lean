import PulseVariation

noncomputable section
namespace LieMemory
open Module Metric Filter Topology
variable {p : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {W : Submodule ℝ F} {H : F}

theorem relative_chart {L : Coordinates p → F}
    (g : L 0 - H ∈ W) {D : Coordinates p → Coordinates p →L[ℝ] W}
    (h : ∀ᶠ x in 𝓝 (0 : Coordinates p), HasFDerivAt L (W.subtypeL.comp (D x)) x) :
    ∃ f : Coordinates p → W,
      (∀ᶠ x in 𝓝 (0:Coordinates p), HasFDerivAt f (D x) x) ∧
      ∀ᶠ x in 𝓝 (0:Coordinates p), L x = H + (f x).val := by
  obtain ⟨q,e⟩ := LinearMap.exists_leftInverse_of_injective W.subtype W.ker_subtype
  let Q := q.toContinuousLinearMap
  have left (z : W) : Q z.val = z := LinearMap.congr_fun e z
  let f := fun x => Q (L x - H)
  have df (x) (hx : HasFDerivAt L (W.subtypeL.comp (D x)) x) :
      HasFDerivAt f (D x) x := by
    have t := Q.hasFDerivAt.comp x (hx.sub_const H)
    have a : Q.comp (W.subtypeL.comp (D x)) = D x := by
      apply ContinuousLinearMap.ext
      intro v
      exact left _
    rw [a] at t
    exact t
  let R := fun x => H + (f x).val
  have eq : L 0 = R 0 := by
    have k : f 0 = ⟨L 0-H,g⟩ := left ⟨_,g⟩
    unfold R
    rw [k]
    change L 0 = H + (L 0 - H)
    abel
  refine ⟨f,h.mono df,?_⟩
  obtain ⟨r,hr,u⟩ := Metric.mem_nhds_iff.mp h
  have dL (x) (hx : x ∈ ball (0:Coordinates p) r) :
      HasFDerivAt L (W.subtypeL.comp (D x)) x := u hx
  have dR (x) (hx : x ∈ ball (0:Coordinates p) r) :
      HasFDerivAt R (W.subtypeL.comp (D x)) x :=
    (W.subtypeL.hasFDerivAt.comp x (df x (dL x hx))).const_add H
  have same : Set.EqOn L R (ball (0:Coordinates p) r) :=
    isOpen_ball.eqOn_of_fderiv_eq (convex_ball _ _).isPreconnected
      (fun x hx => (dL x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (dR x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (dL x hx).fderiv.trans (dR x hx).fderiv.symm)
      (mem_ball_self hr) eq
  exact (show ∀ᶠ x in 𝓝 (0:Coordinates p), x ∈ ball 0 r from ball_mem_nhds _ hr).mono
    fun _ hx => same hx

end LieMemory
