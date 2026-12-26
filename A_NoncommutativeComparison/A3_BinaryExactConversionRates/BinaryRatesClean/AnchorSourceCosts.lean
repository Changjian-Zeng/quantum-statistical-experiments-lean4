import AnchorSource
import AnchorFixedCancelLift

noncomputable section

namespace AnchorRates

open Set
open scoped NNReal

variable {B A : Type*} [CommSemiring B] [Algebra ℝ≥0 B] [CommRing A] [Algebra ℝ A]

def sourcePowers (R : B → B → Prop) (u : ℝ → B) (x y : B) (n : ℕ) : Set ℝ :=
  {t | R (x ^ n) (u t * y ^ n)}

def sourceAux (R : B → B → Prop) (u : ℝ → B) (x y : B) : Set ℝ :=
  {t | ∃ z : B, z ≠ 0 ∧ R (x * z) ((u t * y) * z)}

variable {ν : A →ₐ[ℝ] ℝ} {f : B →+* A} {R : B → B → Prop} {u : ℝ → B}
  {x y : B} {s t r : ℝ}

theorem source_box_unit (d : SourceFrame ν f R u) (hx : SourceBox R u x) :
    ν (f x) = 1 := by
  obtain ⟨a, _, p, _⟩ := hx
  exact (d.preserve p).symm.trans (d.anchor a)

theorem source_map_ne (d : SourceFrame ν f R u) (hx : x ≠ 0) : f x ≠ 0 := by
  obtain ⟨c, _, q⟩ := d.norm x hx
  have p := source_box_unit d q
  intro e
  rw [d.scale, e, smul_zero, map_zero] at p
  exact zero_ne_one p

theorem source_power_sub (d : SourceFrame ν f R u) (n : ℕ) :
    sourcePowers R u x y n ⊆
    powerCosts ν (sourceCone ν f R) (fun a => f (u a)) (f x) (f y) n := by
  intro a ha
  obtain ⟨v, hv, ev⟩ := source_valid d (show R (x ^ n) (u a * y ^ n) from ha)
  exact ⟨v, hv, by simpa only [map_mul, map_pow] using ev⟩

theorem source_power_above (d : SourceFrame ν f R u)
    (hx : SourceBox R u x) (hy : SourceBox R u y) {n : ℕ}
    (h : s ∈ powerCosts ν (sourceCone ν f R) (fun a => f (u a)) (f x) (f y) n)
    (lt : s < t) : t ∈ sourcePowers R u x y n := by
  obtain ⟨v, hv, ev⟩ := h
  have gap : ∃ v ∈ sourceCone ν f R, v.val = f (u s * y ^ n) - f (x ^ n) :=
    ⟨v, hv, by simpa only [map_mul, map_pow] using ev⟩
  have q := d.ord.from_cone (d.ord.box_pow hx n)
    (d.ord.box_mul (d.ord.box_unit s) (d.ord.box_pow hy n)) d.norm d.kernel
    (Set.Subset.rfl (s := sourceCone ν f R)) gap (sub_pos.mpr lt)
  rw [← mul_assoc, ← d.ord.shift, sub_add_cancel] at q
  exact q

theorem source_aux_sub (d : SourceFrame ν f R u) :
    sourceAux R u x y ⊆
    auxCosts ν (Set.range f) (sourceCone ν f R) (fun a => f (u a)) (f x) (f y) := by
  rintro a ⟨z, nz, hz⟩
  obtain ⟨v, hv, ev⟩ := source_valid d hz
  refine ⟨f z, ⟨z, rfl⟩, source_map_ne d nz, v, hv, ?_⟩
  simp only [ev, map_mul]
  ring

theorem source_aux_above (d : SourceFrame ν f R u)
    (hx : SourceBox R u x) (hy : SourceBox R u y)
    (h : s ∈ auxCosts ν (Set.range f) (sourceCone ν f R) (fun a => f (u a)) (f x) (f y))
    (lt : s < t) : t ∈ sourceAux R u x y := by
  obtain ⟨_, ⟨z, rfl⟩, nz, v, hv, ev⟩ := h
  have ne : z ≠ 0 := by
    rintro rfl
    exact nz (map_zero f)
  obtain ⟨c, _, bz⟩ := d.norm z ne
  have nz' : c • z ≠ 0 := by
    have p := source_box_unit d bz
    intro e
    rw [e, map_zero, map_zero] at p
    exact zero_ne_one p
  have gap : ∃ v ∈ sourceCone ν f R, v.val = f ((u s * y) * z) - f (x * z) := by
    refine ⟨v, hv, ?_⟩
    simp only [ev, map_mul]
    ring
  obtain ⟨w, hp⟩ := d.ord.common d.kernel (Set.Subset.rfl (s := sourceCone ν f R)) gap
  have q := d.ord.scale hp c
  rw [smul_add, smul_add, ← mul_smul_comm, ← mul_smul_comm c (u s * y)] at q
  have p := d.ord.cancel (d.ord.box_mul hx bz)
    (d.ord.box_mul (d.ord.box_mul (d.ord.box_unit s) hy) bz) d.norm q (sub_pos.mpr lt)
  rw [← mul_assoc, ← mul_assoc, ← d.ord.shift, sub_add_cancel] at p
  exact ⟨_, nz', p⟩

theorem shift_glb {U V : Set ℝ} (sub : U ⊆ V)
    (lift : ∀ ⦃a b : ℝ⦄, a ∈ V → a < b → b ∈ U) :
    IsGLB U r ↔ IsGLB V r := by
  have e : lowerBounds U = lowerBounds V := by
    ext a
    refine ⟨fun ha b hb => ?_, fun ha b hb => ha (sub hb)⟩
    by_contra! lt
    obtain ⟨c, bc, ca⟩ := exists_between lt
    exact ca.not_ge (ha (lift hb bc))
  unfold IsGLB
  rw [e]

theorem shift_nonempty {U V : Set ℝ} (sub : U ⊆ V)
    (lift : ∀ ⦃a b : ℝ⦄, a ∈ V → a < b → b ∈ U) :
    U.Nonempty ↔ V.Nonempty := by
  refine ⟨fun h => h.mono sub, ?_⟩
  rintro ⟨a, ha⟩
  exact ⟨a+1, lift ha (by linarith)⟩

theorem source_power_glb (d : SourceFrame ν f R u)
    (hx : SourceBox R u x) (hy : SourceBox R u y) (n : ℕ) :
    IsGLB (sourcePowers R u x y n) r ↔
    IsGLB (powerCosts ν (sourceCone ν f R) (fun a => f (u a)) (f x) (f y) n) r :=
  shift_glb (source_power_sub d n) (fun ⦃_ _⦄ h lt => source_power_above d hx hy h lt)

theorem source_aux_glb (d : SourceFrame ν f R u)
    (hx : SourceBox R u x) (hy : SourceBox R u y) :
    IsGLB (sourceAux R u x y) r ↔
    IsGLB (auxCosts ν (Set.range f) (sourceCone ν f R) (fun a => f (u a)) (f x) (f y)) r :=
  shift_glb (source_aux_sub d) (fun ⦃_ _⦄ h lt => source_aux_above d hx hy h lt)

theorem source_power_nonempty (d : SourceFrame ν f R u)
    (hx : SourceBox R u x) (hy : SourceBox R u y) (n : ℕ) :
    (sourcePowers R u x y n).Nonempty ↔
    (powerCosts ν (sourceCone ν f R) (fun a => f (u a)) (f x) (f y) n).Nonempty :=
  shift_nonempty (source_power_sub d n) (fun ⦃_ _⦄ h lt => source_power_above d hx hy h lt)

theorem source_aux_nonempty (d : SourceFrame ν f R u)
    (hx : SourceBox R u x) (hy : SourceBox R u y) :
    (sourceAux R u x y).Nonempty ↔
    (auxCosts ν (Set.range f) (sourceCone ν f R) (fun a => f (u a)) (f x) (f y)).Nonempty :=
  shift_nonempty (source_aux_sub d) (fun ⦃_ _⦄ h lt => source_aux_above d hx hy h lt)

theorem source_power_eq (d : SourceFrame ν f R u)
    (hx : SourceBox R u x) (hy : SourceBox R u y) (n : ℕ)
    (cl : IsClosed (sourcePowers R u x y n)) :
    sourcePowers R u x y n =
    powerCosts ν (sourceCone ν f R) (fun a => f (u a)) (f x) (f y) n := by
  refine Set.Subset.antisymm (source_power_sub d n) ?_
  intro a ha
  have p : Ioi a ⊆ sourcePowers R u x y n := fun _ lt => source_power_above d hx hy ha lt
  have q := closure_minimal p cl
  rw [closure_Ioi] at q
  exact q (Set.mem_Ici.mpr (le_refl a))

end AnchorRates

#print axioms AnchorRates.sourcePowers
#print axioms AnchorRates.sourceAux
#print axioms AnchorRates.source_box_unit
#print axioms AnchorRates.source_map_ne
#print axioms AnchorRates.source_power_sub
#print axioms AnchorRates.source_power_above
#print axioms AnchorRates.source_aux_sub
#print axioms AnchorRates.source_aux_above
#print axioms AnchorRates.shift_glb
#print axioms AnchorRates.shift_nonempty
#print axioms AnchorRates.source_power_glb
#print axioms AnchorRates.source_aux_glb
#print axioms AnchorRates.source_power_nonempty
#print axioms AnchorRates.source_aux_nonempty
#print axioms AnchorRates.source_power_eq

