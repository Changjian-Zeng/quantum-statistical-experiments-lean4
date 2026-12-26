import TwinPinSigns
import PairPinEdge
noncomputable section
namespace TwinPin
open PinnedRates.Faithful AnchorRates
open scoped NNReal
set_option maxHeartbeats 1500000
variable {U x y z : Space} {k j : ℕ}

variable {A : Type 1} [CommRing A] [Algebra ℝ A]
variable (d : Frame U A) (nu : N U) (ne : U ≠ 1)
    (a : Covers U 1 x) (b : Covers U 1 y) (m : ℕ)
    (hx : N x) (hy : N y) (sx : Split U x) (w : Pass U x y)
    (ry : Rel U y)

include ne sx w ry in
theorem reject_signal : ¬ TwinSignals (d.ν 0) (d.ν 1) (positive d) (ordered d)
    ⟨1-shift d nu ^ 2, in_slice d (good_shift d nu 2)⟩
    ⟨gap d nu a b m,gap_slice d nu a b hx hy m⟩ := by
  rintro (⟨ρ,p,c,f,t⟩ | ⟨ρ,p,c,f,t⟩ | ⟨ν,D,r,c,g,f,t⟩)
  · exact (positive_gap d nu ne a b m sx w ρ p c f).not_ge t
  · exact (negative_gap d nu ne a b m sx w ry ρ p c f).not_ge t
  · rcases r with h|h <;> subst ν
    · exact (tangent_gap d nu ne a b m hx hy sx w 0 D c g f).not_ge t
    · exact (tangent_gap d nu ne a b m hx hy sx w 1 D c g f).not_ge t

theorem aux_positive (v : slice d) (h : Reserve U)
    (rej : ¬ TwinSignals (d.ν 0) (d.ν 1) (positive d) (ordered d)
      ⟨1-shift d nu ^ 2, in_slice d (good_shift d nu 2)⟩ v) :
    ∃ z ∈ positive d, z ≠ 0 ∧ good d (z * v.val) := by
  by_cases ok : good d v.val
  · have nz : (1 : A) ≠ 0 := by
      intro e
      exact one_ne_zero (α := ℝ) (by simpa only [map_one,map_zero] using congrArg (d.ν 0) e)
    exact ⟨1,(twin_cones d).one,nz,by rwa [one_mul]⟩
  have sp (z : A) : ∃ p ∈ positive d, ∃ q ∈ positive d, z = p - q := by
    obtain ⟨x,y,e⟩ := d.span z
    exact ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,e⟩
  exact twin_auxiliary_of_tests (limited d nu h v ok) (twin_cones d) sp rej

theorem aux_physical (a : Covers U k x) (b : Covers U k y)
    (ok : ∃ z ∈ positive d, z ≠ 0 ∧ good d (z * (atLayer d a - atLayer d b))) :
    ∃ z : Space, z ≠ 0 ∧ Rel (x*z) (y*z) := by
  obtain ⟨_,⟨s,rfl⟩,ns,t⟩ := ok
  obtain ⟨j,z,p,rfl⟩ := layer_surj s
  change good d (atLayer d p * (atLayer d a - atLayer d b)) at t
  rw [mul_comm,sub_mul,← at_mul d a p,← at_mul d b p] at t
  obtain ⟨n,g⟩ := good_rel d _ _ t rel_cancel
  rw [mul_assoc,mul_assoc] at g
  refine ⟨z * U^n,?_,g⟩
  intro h
  have sh := at_shift d p n
  have e : layer (covers_mul p (covers_base U n)) = 0 := by
    apply Subtype.ext
    change node U (j+n) (z*U^n) = 0
    rw [h,node,map_zero,zero_mul]
  apply ns
  change atLayer d p = 0
  rw [← sh,atLayer,e,map_zero]

include nu ne hx hy sx w ry in
theorem compare_pass (h : Reserve U) (rx : Rel U x) (m : ℕ) :
    ∃ z : Space, z ≠ 0 ∧ Rel (x^(m+1) * z) (y^m * z) := by
  obtain ⟨R,r,alg,⟨f⟩⟩ := make_frame nu
  let a : Covers U 1 x := covered (by rwa [pow_one])
  let b : Covers U 1 y := covered (by rwa [pow_one])
  have q := reject_signal f nu ne a b m hx hy sx w ry
  have t := aux_positive f nu _ h q
  exact aux_physical f (cover_pow a (m+1)) (lift_pow nu b m) t

theorem sharp_compare (hx : N x) (hy : N y) (ne : x ≠ 1)
    (edge : ∀ (i j : Fin 2) (c : ℝ), Bound i j c x → Bound i j c y)
    (test : ∀ U, N U → Pass U x y) (m : ℕ) :
    ∃ z : Space, z ≠ 0 ∧ Rel (x^(m+1) * z) (y^m * z) := by
  obtain ⟨U,nu,rx,sx,py,h⟩ := pin_edge hx ne
  have ng : U ≠ 1 := by
    intro ez
    rw [ez] at rx
    obtain ⟨X,rfl⟩ := tag_surj x
    exact ne ((tag_eq (X := X) (Y := JointGrid.Packet.one _)).mpr
      ⟨rel_tag.mp (forget_unit hx),rel_tag.mp rx⟩)
  exact compare_pass nu ng hx hy sx (test U nu) (py _ hy edge) h rx m

end TwinPin
#print axioms TwinPin.reject_signal
#print axioms TwinPin.aux_positive
#print axioms TwinPin.aux_physical
#print axioms TwinPin.compare_pass
#print axioms TwinPin.sharp_compare