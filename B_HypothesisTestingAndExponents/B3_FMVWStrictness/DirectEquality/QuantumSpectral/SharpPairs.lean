import QuantumSpectral.LatitudeExact

/-! Exact pairs for all Hausdorff distances, and the optimal uniform quadratic constant. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {A B : Space m} {S T : Set (Space m)} {r d : ℝ}

theorem distance_self (ha : A ∈ flatStates m) : traceLength A A = 0 := by
  obtain ⟨P,_,_,_,e⟩ := traceLength_reader ha ha
  rw [sub_self,mul_zero,trace_zero,Complex.zero_re] at e
  linarith

theorem distTo_mem (ht : StateFamily T) (ha : A ∈ T) : distTo A T = 0 :=
  le_antisymm ((distTo_le A ha).trans_eq (distance_self (ht.2 A ha))) (distTo_nonneg A ht)

theorem insert_length (ha : A ∈ flatStates m) (ht : StateFamily T) (ct : IsCompact T) :
    hausdorffLength (insert A T) T = distTo A T := by
  have hs := enlarge_family ha ht
  have g := directed_length_lub hs ht ct
  have k := directed_length_lub ht hs (ct.insert A)
  unfold hausdorffLength
  refine le_antisymm (max_le (g.2 ?_) (k.2 ?_))
    ((show distTo A T ≤ directedLength (insert A T) T from
      g.1 ⟨A,mem_insert _ _,rfl⟩).trans (le_max_left _ _))
  · rintro _ ⟨Y,hY,rfl⟩
    rcases hY with rfl|hY
    · exact le_rfl
    · exact (distTo_mem ht hY).le.trans (distTo_nonneg A ht)
  · rintro _ ⟨Y,hY,rfl⟩
    exact (distTo_mem hs (mem_insert_of_mem _ hY)).le.trans (distTo_nonneg A ht)

theorem sharp_pairs (hd : 0 ≤ d) (hd' : d ≤ 2) :
    ∃ S T : Set (Space 2), StateFamily S ∧ StateFamily T ∧ IsCompact S ∧ IsCompact T ∧
      T ⊆ S ∧ hausdorffLength S T = d ∧
      ∀ r : ℝ, 0 ≤ r → sSup (absoluteDifferences S T r) = cappedLog r (1-d^2/4) := by
  let a := Real.sqrt (1-d^2/4)
  have u : a^2 = 1-d^2/4 := Real.sq_sqrt (by nlinarith)
  have h : a^2 + (d/2)^2 = 1 := by linarith
  let T := range (latitude a (d/2))
  have ht := latitude_family h
  have ct := isCompact_range (latitude_continuous a (d/2))
  have hx : phaseState 0 ∈ flatStates 2 := ⟨phase_positive 0,phase_center_trace⟩
  refine ⟨insert (phaseState 0) T,T,enlarge_family hx ht,ht,ct.insert _,ct,subset_insert _ _,?_,?_⟩
  · rw [insert_length hx ht ct,latitude_distance h (div_nonneg hd (by norm_num))]
    ring
  · intro r hr
    rw [insert_gap hx ht ct hr,latitude_curve h (Real.sqrt_nonneg _) r,u]

private theorem small_threshold {q : ℝ} (hq : 1 < q) {r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ cappedLog r (1-t) < min r (q*t) := by
  obtain ⟨t,ht,u⟩ := exists_between (show 0 < min (1-q⁻¹) (r/q) from
    lt_min (sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)) (div_pos hr (by linarith)))
  obtain ⟨i,j⟩ := lt_min_iff.mp u
  have hq0 : 0 < q := by linarith
  have b : t < 1 := by linarith [inv_pos.mpr hq0]
  have p : 0 < 1-t := by linarith
  have v : (1-t)⁻¹ < q := by
    apply (inv_lt_comm₀ p hq0).mpr
    linarith
  have k : -Real.log (1-t) < q*t := by
    have y := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
    rw [Real.log_inv] at y
    have e : (1-t)⁻¹ - 1 = (1-t)⁻¹ * t := by field_simp; ring
    rw [e] at y
    exact y.trans_lt (mul_lt_mul_of_pos_right v ht)
  refine ⟨t,ht,b,?_⟩
  rw [cappedLog_eq r p,min_eq_right (show q*t ≤ r by
    rw [mul_comm]; exact ((lt_div_iff₀ hq0).mp j).le)]
  exact (min_le_right _ _).trans_lt k

theorem quarter_optimal {c r : ℝ} (hc : 1/4 < c) (hr : 0 < r) :
    ∃ S T : Set (Space 2), StateFamily S ∧ StateFamily T ∧ IsCompact S ∧ IsCompact T ∧
      T ⊆ S ∧ sSup (absoluteDifferences S T r) < min r (c * hausdorffLength S T ^ 2) := by
  obtain ⟨t,ht,u,k⟩ := small_threshold (show 1 < 4*c by linarith) hr
  let d := 2*Real.sqrt t
  have e : d^2 = 4*t := by dsimp [d]; rw [mul_pow,Real.sq_sqrt ht.le]; ring
  have nn : 0 ≤ d := by unfold d; positivity
  obtain ⟨S,T,hs,ht',cs,ct,sub,h,g⟩ := sharp_pairs nn (by nlinarith : d ≤ 2)
  refine ⟨S,T,hs,ht',cs,ct,sub,?_⟩
  rwa [g r hr.le,h,e,show (4*t)/4 = t by ring,show c*(4*t) = 4*c*t by ring]

end QuantumSpectral
