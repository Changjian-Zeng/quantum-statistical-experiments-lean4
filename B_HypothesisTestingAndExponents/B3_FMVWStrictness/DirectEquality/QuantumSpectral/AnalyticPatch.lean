import QuantumSpectral.AnalyticGerms

noncomputable section
open WeakDual Filter
open scoped Classical Topology
namespace QuantumSpectral.Interpolation
abbrev Boundary (A : Type) [NormedCommRing A] [NormedAlgebra ℂ A] :=
  C(characterSpace ℂ A, ℂ)
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

def gh (A : Type) [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A] :
    A →L[ℂ] Boundary A :=
  (gelfandTransform ℂ A).toLinearMap.mkContinuous ‖(1 : A)‖ (by
    intro a
    rw [mul_comm]
    exact ((gelfandTransform ℂ A a).norm_le (by positivity)).mpr
      (fun φ => AlgHom.norm_apply_le_self_mul_norm_one φ a))

def Patch (x : A) (e : Boundary A) (z : ℂ) (D : ℂ → Boundary A) : Prop :=
  ∃ f b : ℂ → A, Germ x z f b ∧
    ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ D w ∧
      gelfandTransform ℂ A (f w) - e = pivot (gelfandTransform ℂ A x) w * D w

theorem patch_exists (x : A) (e : Boundary A) (ee : e * e = e)
    (z : ℂ) (f b : ℂ → A) (hf : Germ x z f b)
    (he : ∀ φ : characterSpace ℂ A, φ x = z → φ (f z) = e φ) :
    ∃ D, Patch x e z D := by
  have h1 : Germ (gelfandTransform ℂ A x) z
      (fun w => gelfandTransform ℂ A (f w)) (fun w => gelfandTransform ℂ A (b w)) := by
    filter_upwards [hf] with w hw
    refine ⟨(gh A).differentiableAt.comp w hw.1, (gh A).differentiableAt.comp w hw.2.1, ?_⟩
    simpa only [pivot, map_sub, map_mul, AlgHom.commutes] using
      congrArg (gelfandTransform ℂ A) hw.2.2
  have h2 : Germ (gelfandTransform ℂ A x) z (fun _ => e) (fun _ => 0) := by
    exact Eventually.of_forall fun w =>
      ⟨differentiableAt_const _,differentiableAt_const _,by rw [ee,sub_self,mul_zero]⟩
  obtain ⟨D,hd⟩ := divide_germs h1 h2 (by
    intro ψ
    obtain ⟨φ,rfl⟩ := (CharacterSpace.continuousMapEval_bijective (characterSpace ℂ A) ℂ).2 ψ
    exact he φ)
  exact ⟨D,f,b,hf,hd⟩

theorem Patch.near {x : A} {e : Boundary A} {z : ℂ} {D : ℂ → Boundary A}
    (h : Patch x e z D) : ∀ᶠ w in 𝓝 z, Patch x e w D := by
  obtain ⟨f,b,hf,hd⟩ := h
  filter_upwards [eventually_eventually_nhds.mpr hf,eventually_eventually_nhds.mpr hd]
    with w h1 h2
  exact ⟨f,b,h1,h2⟩

theorem pivot_cancel {x : A} {z : ℂ} {H : ℂ → Boundary A}
    (hc : ContinuousAt H z)
    (he : ∀ᶠ w in 𝓝 z, pivot (gelfandTransform ℂ A x) w * H w = 0) :
    H z = 0 := by
  apply ContinuousMap.ext
  intro φ
  have ht : Tendsto (fun w => H w φ) (𝓝[≠] z) (𝓝 (H z φ)) :=
    ((ContinuousMap.evalCLM ℂ (M := ℂ) φ).continuous.continuousAt.comp hc).continuousWithinAt
  have hn : ∀ᶠ w in 𝓝[≠] z, w ≠ φ x := by
    by_cases h : z = φ x
    · rw [← h]
      exact self_mem_nhdsWithin
    · exact (eventually_ne_nhds h).filter_mono nhdsWithin_le_nhds
  have hz : (fun w => H w φ) =ᶠ[𝓝[≠] z] fun _ => (0 : ℂ) := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,hn] with w hw nw
    have hm : (w - φ x) * H w φ = 0 :=
      congrArg (fun a : Boundary A => a φ) hw
    exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr nw)
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' hz.symm)

theorem patch_unique {x : A} {e : Boundary A} {z : ℂ} {D E : ℂ → Boundary A}
    (h : Patch x e z D) (k : Patch x e z E) :
    D z - E z ∈ LinearMap.range (gelfandTransform ℂ A).toLinearMap := by
  obtain ⟨f,b,hf,hd⟩ := h
  obtain ⟨g,c,hg,he⟩ := k
  obtain ⟨P,hp⟩ := divide_germs hf hg (by
    intro φ hφ
    have a : φ (f z) - e φ = (z - φ x) * D z φ :=
      congrArg (fun a : Boundary A => a φ) hd.self_of_nhds.2
    have a' : φ (g z) - e φ = (z - φ x) * E z φ :=
      congrArg (fun a : Boundary A => a φ) he.self_of_nhds.2
    rw [hφ,sub_self,zero_mul] at a a'
    exact (sub_eq_zero.mp a).trans (sub_eq_zero.mp a').symm)
  refine ⟨P z, Eq.symm (sub_eq_zero.mp ?_)⟩
  apply pivot_cancel (x:=x) (z:=z)
    (H:= fun w => D w - E w - gelfandTransform ℂ A (P w))
  · exact ((hd.self_of_nhds.1.continuousAt.sub he.self_of_nhds.1.continuousAt).sub
      ((gh A).continuous.continuousAt.comp hp.self_of_nhds.1.continuousAt))
  filter_upwards [hd,he,hp] with w dw ew pw
  have q : gelfandTransform ℂ A (f w) - gelfandTransform ℂ A (g w) =
      pivot (gelfandTransform ℂ A x) w * gelfandTransform ℂ A (P w) := by
    simpa only [pivot, map_sub, map_mul, AlgHom.commutes] using
      congrArg (gelfandTransform ℂ A) pw.2
  rw [mul_sub, mul_sub, ← dw.2, ← ew.2, ← q, sub_sub_sub_cancel_right, sub_self]

end QuantumSpectral.Interpolation
