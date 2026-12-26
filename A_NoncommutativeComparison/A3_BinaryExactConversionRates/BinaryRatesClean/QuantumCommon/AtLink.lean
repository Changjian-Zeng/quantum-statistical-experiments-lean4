import QuantumCommon.AtLaw
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 2000000
variable {D : Type} [Fintype D] [DecidableEq D]

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq O}

theorem atLink {s t : D → ℝ} {p q : Fin 2 → D → ℝ}
    (hs : ∀ x, s x ∈ Set.Icc (0:ℝ) 1)
    (ht : ∀ x, t x ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ i x, 0 ≤ p i x) (hm : ∀ i, ∑ x, p i x ≤ 1)
    (hq : ∀ i x, 0 ≤ q i x) (hn : ∀ i, ∑ x, q i x ≤ 1)
    (hpre : Exact Z (atTagged s p)) (hpost : Exact (atTagged t q) Y)
    (hc : ∀ x, s x ≤ sqrt (jdTagShare (p 0 x) (q 0 x)) *
      sqrt (jdTagShare (p 1 x) (q 1 x)) * t x) :
    JdTagged Z Y := by
  let H := Option D × Fin 2
  let A := assemble (δ := fun _ : Fin 2 => Option D) (atFrame (atOverlap s))
  have he (x y : Option D) : (Aᴴ*A) ⟨0,x⟩ ⟨1,y⟩ =
      if x=y then (atOverlap s x : ℂ) else 0 := by
    change ((atFrame (atOverlap s) 0)ᴴ * atFrame (atOverlap s) 1) x y = _
    rw [atFrame_cross _ (fun g => (atOverlap_bounds hs g).1)
      (fun g => (atOverlap_bounds hs g).2),diagonal_apply]
  refine ⟨H,H,Option D,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,A,fun i => atLaw (p i),fun i => atLaw (q i),atTagged t q,
    atVec (atOverlap t),hpre,hpost,atTagged_state ht hq hn,?_,
    fun i => atLaw_nonneg (hp i) (hm i),fun i => atLaw_nonneg (hq i) (hn i),?_,?_,?_,?_⟩
  · exact atFrame_iso _ (fun g => (atOverlap_bounds hs g).1) (fun g => (atOverlap_bounds hs g).2)
  · exact fun x y h => (he x y).trans (ite_eq_right h)
  · intro i x
    rw [atFrame_dot _ (fun g => (atOverlap_bounds ht g).1)
      (fun g => (atOverlap_bounds ht g).2),ite_eq_left rfl,ite_eq_left rfl]
  · intro i
    exact (atMix_sum _ _ _).symm.le
  · intro x
    rw [he,ite_eq_left rfl,atFrame_dot _ (fun g => (atOverlap_bounds ht g).1)
      (fun g => (atOverlap_bounds ht g).2),ite_eq_left rfl,ite_eq_right (by decide),
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (atOverlap_bounds hs x).1,abs_of_nonneg (atOverlap_bounds ht x).1]
    cases x with
    | none => simp [atOverlap]
    | some x => exact hc x

end QuantumCommon
