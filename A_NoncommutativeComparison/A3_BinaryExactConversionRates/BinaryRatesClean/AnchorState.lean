import Mathlib

namespace AnchorRates

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

structure OrderBase (K : Set V) (e : V) : Prop where
  zero : (0 : V) ∈ K
  add : ∀ {x y}, x ∈ K → y ∈ K → x + y ∈ K
  smul : ∀ {a : ℝ} {x}, 0 ≤ a → x ∈ K → a • x ∈ K
  unit : e ∈ K
  proper : -e ∉ K
  bound : ∀ v, ∃ a : ℝ, a • e - v ∈ K

def anchorStates (K : Set V) (e : V) : Set (V → ℝ) :=
  {f | (∀ x y, f (x + y) = f x + f y) ∧ (∀ (a : ℝ) x, f (a • x) = a * f x) ∧
       (∀ x ∈ K, 0 ≤ f x) ∧ f e = 1}

variable {K : Set V} {e : V}

theorem state_nonempty (h : OrderBase K e) : (anchorStates K e).Nonempty := by
  have ne : e ≠ 0 := by
    intro he
    exact h.proper (by rw [he, neg_zero]; exact h.zero)
  let C : PointedCone ℝ V :=
    { carrier := K
      zero_mem' := h.zero
      add_mem' := fun hx hy => h.add hx hy
      smul_mem' := fun a _ hx => h.smul a.property hx }
  let f : V →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton e 1 ne
  have pos : ∀ x : f.domain, (x : V) ∈ C → 0 ≤ f x := by
    rintro ⟨x, hx⟩ hxc
    change x ∈ Submodule.span ℝ {e} at hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hc : 0 ≤ c := by
      by_contra! hn
      apply h.proper
      have ht := h.smul (neg_nonneg.mpr (inv_nonpos.mpr hn.le)) (show c • e ∈ K from hxc)
      rwa [smul_smul, neg_mul, inv_mul_cancel₀ hn.ne, neg_smul, one_smul] at ht
    let u : f.domain := ⟨e, Submodule.mem_span_singleton_self e⟩
    have one : f u = 1 := LinearPMap.mkSpanSingleton_apply ℝ ℝ (σ := RingHom.id ℝ) ne 1
    change 0 ≤ f (c • u)
    rw [f.map_smul, one]
    simpa only [RingHom.id_apply, smul_eq_mul, mul_one] using hc
  have dense : ∀ y, ∃ x : f.domain, (x : V) + y ∈ C := by
    intro y
    obtain ⟨a, ha⟩ := h.bound (-y)
    refine ⟨⟨a • e, Submodule.mem_span_singleton.mpr ⟨a, rfl⟩⟩, ?_⟩
    rw [sub_neg_eq_add] at ha
    exact ha
  obtain ⟨g, ext, hg⟩ := riesz_extension C f pos dense
  refine ⟨g, map_add g, fun a x => map_smul g a x, hg, ?_⟩
  have u := ext ⟨e, Submodule.mem_span_singleton_self e⟩
  exact u.trans (LinearPMap.mkSpanSingleton_apply ℝ ℝ (σ := RingHom.id ℝ) ne 1)

theorem state_closed (K : Set V) (e : V) : IsClosed (anchorStates K e) := by
  simp only [anchorStates, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply (x + y)) ((continuous_apply x).add (continuous_apply y))
  · exact isClosed_iInter fun a => isClosed_iInter fun x =>
      isClosed_eq (continuous_apply (a • x)) (continuous_const.mul (continuous_apply x))
  · exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_apply x)
  · exact isClosed_eq (continuous_apply e) continuous_const

theorem state_compact (h : OrderBase K e) : IsCompact (anchorStates K e) := by
  choose a ha using h.bound
  have upper (f : V → ℝ) (hf : f ∈ anchorStates K e) (x : V) : f x ≤ a x := by
    have hx := hf.2.2.1 _ (ha x)
    rw [sub_eq_add_neg, hf.1, hf.2.1, hf.2.2.2, ← neg_one_smul ℝ x, hf.2.1] at hx
    linarith
  refine IsCompact.of_isClosed_subset
    (isCompact_Icc (a := fun x => -a (-x)) (b := a)) (state_closed K e) ?_
  intro f hf
  refine ⟨fun x => ?_, upper f hf⟩
  have hx := upper f hf (-x)
  have hneg := hf.2.1 (-1) x
  rw [neg_one_smul] at hneg
  change -a (-x) ≤ f x
  linarith

theorem state_convex (K : Set V) (e : V) : Convex ℝ (anchorStates K e) := by
  rintro f ⟨fa, fs, fp, fe⟩ g ⟨ga, gs, gp, ge⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fa, ga]
    ring
  · intro r x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fs, gs]
    ring
  · intro x hx
    exact add_nonneg (mul_nonneg ha (fp x hx)) (mul_nonneg hb (gp x hx))
  · simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fe, ge, mul_one] using hab

theorem anchor_states (h : OrderBase K e) :
    (anchorStates K e).Nonempty ∧ IsCompact (anchorStates K e) ∧ Convex ℝ (anchorStates K e) :=
  ⟨state_nonempty h, state_compact h, state_convex K e⟩

end AnchorRates

#print axioms AnchorRates.OrderBase
#print axioms AnchorRates.anchorStates
#print axioms AnchorRates.state_nonempty
#print axioms AnchorRates.state_closed
#print axioms AnchorRates.state_compact
#print axioms AnchorRates.state_convex
#print axioms AnchorRates.anchor_states
