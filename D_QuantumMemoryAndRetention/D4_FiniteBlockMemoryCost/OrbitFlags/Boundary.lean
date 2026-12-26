import Diag

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Filter Set
open scoped Topology
namespace QRate

def regular (t : ℝ) : Prop := t ≠ 0 ∧ t ≠ 1

def minimalQ (X R : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 1/2 ≤ t then X t else (t / (1-t)) * R (1-t)

def quot (X Y : ℝ → ℝ) (t : ℝ) : ℝ := minimalQ X X t / minimalQ Y Y t

theorem negative_factor {t : ℝ} (ht : t < 0) : t / (1-t) < 0 :=
  div_neg_of_neg_of_pos ht (by linarith)

theorem raw_zero (X Y : ℝ → ℝ) : quot X Y 0 = 0 := by
  norm_num [quot,minimalQ]

theorem regular_quot (X Y : ℝ → ℝ) {t : ℝ} (ht : regular t) :
    quot X Y t = X (max t (1-t)) / Y (max t (1-t)) := by
  unfold quot minimalQ
  split
  next h => rw [max_eq_left (by linarith)]
  next h =>
    rw [max_eq_right (by linarith)]
    exact mul_div_mul_left _ _ (div_ne_zero ht.1 (by linarith : 1-t ≠ 0))

theorem quot_lower (X Y : ℝ → ℝ)
    (h : ∀ t : ℝ, 1/2 ≤ t → t ≠ 1 → Y t ≤ X t ∧ 0 < Y t)
    {t : ℝ} (ht : regular t) : 1 ≤ quot X Y t := by
  rw [regular_quot X Y ht]
  have hl : 1/2 ≤ max t (1-t) := by
    linarith only [le_max_left t (1-t),le_max_right t (1-t)]
  have hn : max t (1-t) ≠ 1 := by
    rcases max_choice t (1-t) with hp|hp
    · rw [hp]
      exact ht.2
    · rw [hp]
      exact fun he => ht.1 (by linarith)
  obtain ⟨hle,hp⟩ := h _ hl hn
  exact (one_le_div hp).mpr hle

theorem closed_point (X Y : ℝ → ℝ)
    (h : ∀ t : ℝ, 1/2 ≤ t → t ≠ 1 → Y t ≤ X t ∧ 0 < Y t) :
    closure (quot X Y '' {t | regular t}) ⊆ Ici 1 := by
  refine closure_minimal ?_ isClosed_Ici
  rintro _ ⟨t,ht,rfl⟩
  exact quot_lower X Y h ht

theorem closed_lower (X Y : ℝ → ℝ)
    (h : ∀ t : ℝ, 1/2 ≤ t → t ≠ 1 → Y t ≤ X t ∧ 0 < Y t) :
    1 ≤ sInf (closure (quot X Y '' {t | regular t})) := by
  have hr : regular 2 := by norm_num [regular]
  exact le_csInf ⟨_,subset_closure ⟨2,hr,rfl⟩⟩ (fun _ hv => closed_point X Y h hv)

theorem extended_range (X Y f : ℝ → ℝ)
    (hf : ∀ t, regular t → f t = quot X Y t)
    (h0 : Tendsto (quot X Y) (𝓝[≠] 0) (𝓝 (f 0)))
    (h1 : Tendsto (quot X Y) (𝓝[≠] 1) (𝓝 (f 1))) :
    Set.range f ⊆ closure (quot X Y '' {t | regular t}) := by
  rintro _ ⟨t,rfl⟩
  by_cases ht : t = 0
  · subst t
    apply mem_closure_of_tendsto h0
    filter_upwards [self_mem_nhdsWithin,eventually_ne_nhdsWithin zero_ne_one] with x hx hx'
    exact ⟨x,⟨hx,hx'⟩,rfl⟩
  by_cases ht' : t = 1
  · subst t
    apply mem_closure_of_tendsto h1
    filter_upwards [self_mem_nhdsWithin,eventually_ne_nhdsWithin one_ne_zero] with x hx hx'
    exact ⟨x,⟨hx',hx⟩,rfl⟩
  exact subset_closure ⟨t,⟨ht,ht'⟩,(hf t ⟨ht,ht'⟩).symm⟩

theorem extended_lower (X Y f : ℝ → ℝ)
    (h : ∀ t : ℝ, 1/2 ≤ t → t ≠ 1 → Y t ≤ X t ∧ 0 < Y t)
    (hf : ∀ t, regular t → f t = quot X Y t)
    (h0 : Tendsto (quot X Y) (𝓝[≠] 0) (𝓝 (f 0)))
    (h1 : Tendsto (quot X Y) (𝓝[≠] 1) (𝓝 (f 1))) :
    1 ≤ ⨅ t, f t := by
  exact le_ciInf fun t => closed_point X Y h
    (extended_range X Y f hf h0 h1 (Set.mem_range_self t))

end QRate

namespace QCert
open Matrix Unitary
open scoped ComplexOrder

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {ρ σ : Sq I} {A B : Sq J} {t : ℝ}

/-- Equation (11b) puts square roots of the first argument on the outside. -/
def paperD (ρ σ : Sq I) (t : ℝ) : ℝ :=
  if 1/2 ≤ t then
    Real.log (trace (mpow (mpow ρ (1/2) * mpow σ ((1-t)/t) * mpow ρ (1/2)) t)).re / (t-1)
  else
    Real.log (trace (mpow (mpow σ (1/2) * mpow ρ (t/(1-t)) * mpow σ (1/2)) (1-t))).re / (t-1)

theorem spectral_trace_eq (hr : ρ.PosDef) (hs : σ.PosDef)
    (h : ρ.charpoly = σ.charpoly) (t : ℝ) :
    trace (mpow ρ t) = trace (mpow σ t) := by
  have he := (hr.1.eigenvalues_eq_eigenvalues_iff hs.1).mpr h
  have hu : (hr.1.eigenvectorUnitary : Sq I)ᴴ * (hr.1.eigenvectorUnitary : Sq I) = 1 :=
    coe_star_mul_self hr.1.eigenvectorUnitary
  have hv : (hs.1.eigenvectorUnitary : Sq I)ᴴ * (hs.1.eigenvectorUnitary : Sq I) = 1 :=
    coe_star_mul_self hs.1.eigenvectorUnitary
  rw [mpow_eq hr.1,mpow_eq hs.1,trace_mul_cycle,hu,Matrix.one_mul]
  rw [trace_mul_cycle,hv,Matrix.one_mul,he]

theorem paper_trace (hr : ρ.PosDef) (hs : σ.PosDef) (t : ℝ) :
    trace (mpow (mpow ρ (1/2) * mpow σ ((1-t)/t) * mpow ρ (1/2)) t) =
    sandTrace ρ σ t := by
  let U := mpow ρ (1/2)
  let V := mpow σ ((1-t)/(2*t))
  have hu : U * U = ρ := by
    unfold U
    rw [← mpow_add hr,show (1:ℝ)/2+1/2 = 1 by norm_num,mpow_one hr]
  have hv : V * V = mpow σ ((1-t)/t) := by
    unfold V
    rw [← mpow_add hs,show (1-t)/(2*t)+(1-t)/(2*t)=(1-t)/t by ring]
  have pos : (U * mpow σ ((1-t)/t) * U).PosDef := by
    have h := mpow_posDef hr (1/2)
    have hx := h.isUnit.posDef_star_right_conjugate_iff.mpr (mpow_posDef hs ((1-t)/t))
    rw [Matrix.star_eq_conjTranspose,h.1.eq] at hx
    exact hx
  refine spectral_trace_eq pos (sandMat_posDef hr hs t) ?_ t
  have he := Matrix.charpoly_mul_comm (U * V) (V * U)
  rw [← Matrix.mul_assoc, Matrix.mul_assoc U V V,hv,
    ← Matrix.mul_assoc (V * U) U V,Matrix.mul_assoc V U U,hu] at he
  exact he

theorem paper_eq (hr : ρ.PosDef) (hs : σ.PosDef) (ht : QRate.regular t) :
    paperD ρ σ t = QRate.minimalQ (renyi ρ σ) (renyi σ ρ) t := by
  unfold paperD QRate.minimalQ renyi
  split
  · rw [paper_trace hr hs]
  · have e := paper_trace hs hr (1-t)
    rw [show 1-(1-t) = t by ring] at e
    rw [e,show 1-t-1 = -t by ring]
    have ht0 := ht.1
    have ht1 : 1-t ≠ 0 := sub_ne_zero.mpr ht.2.symm
    have ht2 : t-1 ≠ 0 := sub_ne_zero.mpr ht.2
    field_simp
    ring

theorem paper_ratio (hr : ρ.PosDef) (hs : σ.PosDef) (ha : A.PosDef) (hb : B.PosDef)
    (hrev : ∀ s : ℝ, 1/2 ≤ s → s ≠ 1 → renyi σ ρ s = renyi ρ σ s)
    (hrev' : ∀ s : ℝ, 1/2 ≤ s → s ≠ 1 → renyi B A s = renyi A B s)
    (ht : QRate.regular t) :
    paperD ρ σ t / paperD A B t = QRate.quot (renyi ρ σ) (renyi A B) t := by
  rw [paper_eq hr hs ht,paper_eq ha hb ht]
  unfold QRate.quot QRate.minimalQ
  split
  · rfl
  next h =>
    have hl : 1/2 ≤ 1-t := by linarith
    have hn : 1-t ≠ 1 := fun he => ht.1 (by linarith)
    rw [hrev _ hl hn,hrev' _ hl hn]

end QCert
#print axioms QRate.regular
#print axioms QRate.minimalQ
#print axioms QRate.quot
#print axioms QRate.negative_factor
#print axioms QRate.raw_zero
#print axioms QRate.regular_quot
#print axioms QRate.quot_lower
#print axioms QRate.closed_point
#print axioms QRate.closed_lower
#print axioms QRate.extended_range
#print axioms QRate.extended_lower
#print axioms QCert.paperD
#print axioms QCert.spectral_trace_eq
#print axioms QCert.paper_trace
#print axioms QCert.paper_eq
#print axioms QCert.paper_ratio
