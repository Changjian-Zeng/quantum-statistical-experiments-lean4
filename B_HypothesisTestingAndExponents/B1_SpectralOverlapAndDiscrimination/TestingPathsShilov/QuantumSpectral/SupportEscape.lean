import QuantumSpectral.UniformSupport

/-! Failure of a support bound is detected at finite length and persists under perturbations. -/
namespace QuantumSpectral
open Matrix Set Filter
open scoped MatrixOrder ComplexOrder Topology

variable {m : ℕ} {K : Type} {A : K → Space m} {C : Space m} {j k N M : ℕ}

/-- Smaller supports may be padded with zero weights. -/
theorem Through.weaken (h : Through j A C M) (hj : j ≤ k) (hn : N ≤ M) :
    Through k A C N := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨p,w,hw,h⟩ := h
  have ne : Nonempty (Fin j) := by
    by_contra! empty
    have one := hw.2
    simp at one
  obtain ⟨o⟩ := ne
  let u : Fin d → K := fun _ => p o
  let z : Fin d → ℝ := fun _ => 0
  refine ⟨Fin.append p u,Fin.append w z,⟨?_,?_⟩,?_⟩
  · intro i
    refine Fin.addCases (fun x => ?_) (fun y => ?_) i
    · rw [Fin.append_left]
      exact hw.1 x
    · rw [Fin.append_right]
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, z, Finset.sum_const_zero,
      hw.2, add_zero]
  · intro n hN
    simpa only [MixedDom,Fin.sum_univ_add,Function.comp_apply,Fin.append_left,
      Fin.append_right,z,zero_smul,Finset.sum_const_zero,add_zero] using h n (hN.trans hn)

theorem Supports.through (h : Supports j A C) (hj : j ≤ k) (N : ℕ) : Through k A C N := by
  obtain ⟨p,w,hw,h⟩ := h
  exact Through.weaken (j := j) (M := N) ⟨p,w,hw,fun n _ => h n⟩ hj le_rfl

variable [TopologicalSpace K] [CompactSpace K]

theorem support_escape {X : Type} [TopologicalSpace X] (B : X → K → Space m)
    (kb : Continuous (fun p : X × K => B p.1 p.2)) {x : X}
    (h : ¬ Supports k (B x) C) :
    ∃ N : ℕ, ∀ᶠ y in 𝓝 x, ∀ j ≤ k, ∀ M ≥ N, ¬ Through j (B y) C M := by
  have hx : Continuous (B x) := kb.comp (continuous_const.prodMk continuous_id)
  obtain ⟨N,hn⟩ := not_forall.mp (mt (support_cutoffs k hx C).mpr h)
  have out : ∀ᶠ y in 𝓝 x, ¬ Through k (B y) C N :=
    (through_closed k N B C kb).isOpen_compl.mem_nhds hn
  exact ⟨N,out.mono fun _ hy _ hj _ hM e => hy (e.weaken hj hM)⟩

theorem perturb_escape (ka : Continuous A) (h : ¬ Supports k A C) :
    ∃ N : ℕ, ∀ᶠ ε : ℝ in 𝓝 0, ∀ j ≤ k, ∀ M ≥ N,
      ¬ Through j (fun x => A x + ε • (1 : Space m)) C M := by
  let B : ℝ → K → Space m := fun ε x => A x + ε • (1 : Space m)
  have kb : Continuous (fun p : ℝ × K => B p.1 p.2) :=
    (ka.comp continuous_snd).add (continuous_fst.smul continuous_const)
  exact support_escape B kb (x := 0) (by simpa [B] using h)

theorem support_diverges (ka : Continuous A) (h : ¬ AtomicDom A C)
    (s : ℝ → ℕ)
    (approach : ∀ᶠ ε : ℝ in 𝓝[>] 0, Supports (s ε) (fun x => A x + ε • (1 : Space m)) C) :
    Tendsto s (𝓝[>] 0) atTop := by
  apply tendsto_atTop.2
  intro k
  obtain ⟨N,out⟩ := perturb_escape ka (k := k) (C := C) (fun g => h ⟨k,g⟩)
  filter_upwards [approach, out.filter_mono nhdsWithin_le_nhds] with ε good bad
  exact (lt_of_not_ge fun le => bad (s ε) le N le_rfl (good.through le_rfl N)).le

end QuantumSpectral
