import DivergenceBarycenter.Compact
import DivergenceBarycenter.Separation

noncomputable section
open Set Filter Topology MeasureTheory
namespace DivergenceBarycenter

open scoped CompactlySupported
variable {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

theorem regular_state (L : C(K, ℝ) →ₗ[ℝ] ℝ) (pos : ∀ f, 0 ≤ f → 0 ≤ L f)
    (unit : L 1 = 1) :
    ∃ μ : Measure K, IsProbabilityMeasure μ ∧ μ.Regular ∧ ∀ f : C(K, ℝ), (∫ k, f k ∂μ) = L f := by
  let A : C_c(K, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => L f.toContinuousMap
      map_add' := fun f g => L.map_add f.toContinuousMap g.toContinuousMap
      map_smul' := fun r f => L.map_smul r f.toContinuousMap }
  let B := PositiveLinearMap.mk₀ A fun f hf => pos f.toContinuousMap hf
  let μ := RealRMK.rieszMeasure B
  have e (f : C(K,ℝ)) : (∫ k, f k ∂μ) = L f :=
    RealRMK.integral_rieszMeasure B ⟨f,HasCompactSupport.of_compactSpace _⟩
  refine ⟨μ, isProbabilityMeasure_iff_real.mpr ?_, inferInstance, e⟩
  simpa using (e 1).trans unit

variable {X : Type*} {S : System X} {P : Set (X → ℝ)} {D : X → ℝ}

def centered (P : Set (X → ℝ)) (S : System X) (D : X → ℝ) (x : X) :
    C(spectrum S P,ℝ) := coord x - D x • (1 : C(spectrum S P,ℝ))

def differences (a : Additive S D) (t : Tests S P) : AddSubgroup C(spectrum S P,ℝ) :=
  let F := centered P S D
  have add (x y) : F (S.prod x y) = F x + F y := by
    ext k
    change k.val (S.prod x y) - D (S.prod x y)*1 = k.val x - D x*1 + (k.val y - D y*1)
    rw [(t.laws k).1.prod,a.prod]
    ring
  { carrier := {g | ∃ x y, g = F x - F y}
    zero_mem' := ⟨S.unit,S.unit,(sub_self _).symm⟩
    neg_mem' := by
      rintro _ ⟨x,y,rfl⟩
      exact ⟨y,x,neg_sub _ _⟩
    add_mem' := by
      rintro _ _ ⟨x,y,rfl⟩ ⟨u,v,rfl⟩
      exact ⟨S.prod x u,S.prod y v,by rw [add,add]; abel⟩ }

theorem Tests.state (t : Tests S P) (d : Divergence S D) (du : D S.ref = 1)
    [CompactSpace (spectrum S P)] :
    ∃ L : C(spectrum S P,ℝ) →ₗ[ℝ] ℝ, (∀ f, 0 ≤ f → 0 ≤ L f) ∧ L 1 = 1 ∧
      ∀ x, L (coord x) = D x := by
  let G := differences d.toAdditive t
  have ne : Nonempty (spectrum S P) := by
    by_contra hn
    have e := t.compare d S.unit S.ref (fun k hk => (hn ⟨⟨k,hk⟩⟩).elim)
    rw [du,d.unit] at e
    norm_num at e
  have bad : ∀ f ∈ G, ¬∀ k, 0 < f k := by
    rintro _ ⟨x,y,rfl⟩ h
    let g : C(spectrum S P,ℝ) := coord x - coord y
    obtain ⟨k,_,hk⟩ := isCompact_univ.exists_isMinOn univ_nonempty g.continuous.continuousOn
    have e := h k
    change 0 < (k.val x - D x*1) - (k.val y - D y*1) at e
    obtain ⟨n,a,b,_,ha,hb⟩ := real_gap (x := D x - D y) (y := g k)
      (by change _ < k.val x - k.val y; linarith)
    let W (u : X) (m : ℕ) := S.prod (S.pow u n) (S.pow S.ref m)
    have calcW (f : X → ℝ) (hf : Divergence S f) (hu : f S.ref = 1) (u m) :
        f (W u m) = n*f u + m := by
      simp [W,hf.prod,hf.pow,hu]
    have cmp : D (W y a) ≤ D (W x b) := by
      apply t.compare d
      intro z hz
      obtain ⟨dz,uz⟩ := t.laws ⟨z,hz⟩
      rw [calcW z dz uz,calcW z dz uz]
      have le := hb.trans_le (mul_le_mul_of_nonneg_left
        (hk (mem_univ (⟨z,hz⟩ : spectrum S P))) (Nat.cast_nonneg _))
      change _ < (n:ℝ) * (z x - z y) at le
      linarith
    rw [calcW D d du,calcW D d du] at cmp
    linarith
  obtain ⟨L,hL,h1,hG⟩ := separate G bad
  refine ⟨L,hL,h1,fun x => ?_⟩
  have e := hG _ (show centered P S D x - centered P S D S.unit ∈ G from ⟨x,S.unit,rfl⟩)
  have z : (coord S.unit : C(spectrum S P,ℝ)) = 0 :=
    ContinuousMap.ext fun k => (t.laws k).1.unit
  simpa [centered,z,d.unit,h1,sub_eq_zero] using e

def Represented (S : System X) (P : Set (X → ℝ)) (D : X → ℝ) : Prop :=
  letI := borel (spectrum S P)
  ∃ μ : Measure (spectrum S P), IsProbabilityMeasure μ ∧ μ.Regular ∧
    ∀ x, D x = D S.ref * ∫ k, k.val x ∂μ

theorem Tests.represent (t : Tests S P) (d : Divergence S D) :
    D = 0 ∨ (0 < D S.ref ∧ Represented S P D) := by
  rcases (d.nonneg S.ref).eq_or_lt with h|h
  · left
    funext x
    obtain ⟨n,hn⟩ := S.prepare x
    have e := d.mono _ _ hn
    rw [d.pow,← h,mul_zero] at e
    exact e.antisymm (d.nonneg x)
  right
  let _ := borel (spectrum S P)
  let _ : BorelSpace (spectrum S P) := ⟨rfl⟩
  let _ : CompactSpace (spectrum S P) := isCompact_iff_compactSpace.mp t.compact
  obtain ⟨L,p,u,c⟩ := t.state (d.normed h) (div_self h.ne')
  obtain ⟨μ,pr,reg,e⟩ := regular_state L p u
  refine ⟨h,μ,pr,reg,fun x => ?_⟩
  change D x = D S.ref * ∫ k, coord x k ∂μ
  rw [e,c,normalize,mul_div_cancel₀ _ h.ne']

end DivergenceBarycenter
