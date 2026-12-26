import QuantumSpectral.PathLoss
import QuantumSpectral.BallRadii
import Mathlib.Topology.Connected.PathConnected

noncomputable section
namespace QuantumSpectral
open Matrix Set Filter
open scoped Matrix.Norms.Frobenius Topology

variable {m : ℕ} {A B S R : Set (Space m)} {a t δ : ℝ}

/-- Affine maps preserving the original set preserve its polynomial hull. -/
theorem hull_affine {c : ℂ} {D Z : Space m}
    (h : ∀ X ∈ A, c • X + D ∈ A) (hz : Z ∈ hull A) : c • Z + D ∈ hull A := by
  intro f hf b hb
  exact hz _ (hf.affine c D) b fun X hx => hb _ (h X hx)

private theorem short_segment (h : Thick (A ∪ B) a {D | ‖D‖ ≤ δ})
    {X Y : Space m} (hx : X ∈ hull (A ∪ B)) (tx : X.trace = (t:ℂ))
    (ty : Y.trace = (t:ℂ)) (d : ‖(a:ℂ) • Y - (a:ℂ) • X‖ ≤ δ) :
    JoinedIn {Z ∈ hull (A ∪ B) | Z.trace = ((a*t:ℝ):ℂ)} ((a:ℂ) • X) ((a:ℂ) • Y) := by
  let D := (a:ℂ) • Y - (a:ℂ) • X
  have tr : D.trace = 0 := by
    unfold D
    rw [trace_sub,trace_smul,trace_smul,tx,ty,sub_self]
  refine JoinedIn.ofLine (f := fun r : ℝ => (a:ℂ) • X + (r:ℂ) • D)
    (by fun_prop) (by simp) (by simp [D]) ?_
  rintro _ ⟨r,hr,rfl⟩
  have small : ‖(r:ℂ) • D‖ ≤ δ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans d
  constructor
  · exact hull_affine (fun Z hz => h _ hz _ small) hx
  · rw [trace_add,trace_smul,trace_smul,tr,smul_zero,add_zero,tx,smul_eq_mul,
      Complex.ofReal_mul]

private theorem split_reachable (hd : 0 < δ)
    (ha : Thick A a {D | ‖D‖ ≤ δ}) (hb : Thick B a {D | ‖D‖ ≤ δ})
    (miss : ¬ SlicePath A B (a*t)) :
    ∃ U : Set {Z : Space m // Z ∈ hull (A ∪ B) ∧ Z.trace = (t:ℂ)},
      IsClopen U ∧ (∀ Z, Z.val ∈ A → Z ∈ U) ∧ (∀ Z, Z.val ∈ B → Z ∉ U) := by
  let E := {Z : Space m // Z ∈ hull (A ∪ B) ∧ Z.trace = (t:ℂ)}
  let V := {Z ∈ hull (A ∪ B) | Z.trace = ((a*t:ℝ):ℂ)}
  let f : E → Space m := fun Z => (a:ℂ) • Z.val
  let U : Set E := {Z | ∃ X ∈ A, JoinedIn V X (f Z)}
  have h : Thick (A ∪ B) a {D | ‖D‖ ≤ δ} := by
    intro Z hz D hu
    exact hz.imp (fun hz => ha _ hz D hu) (fun hz => hb _ hz D hu)
  have local_join (X : E) : ∀ᶠ Y in 𝓝 X, JoinedIn V (f X) (f Y) := by
    have hc : Continuous (fun Y : E => ‖f Y - f X‖) := by unfold f; fun_prop
    have zero : ‖f X - f X‖ < δ := by simpa using hd
    exact (hc.continuousAt.tendsto.eventually_lt_const zero).mono fun Y hy =>
      short_segment h X.property.1 X.property.2 Y.property.2 hy.le
  have push {X Y : E} (hx : X ∈ U) (link : JoinedIn V (f X) (f Y)) : Y ∈ U := by
    obtain ⟨Z,hZ,path⟩ := hx
    exact ⟨Z,hZ,path.trans link⟩
  have hz : (0 : Space m) ∈ {D | ‖D‖ ≤ δ} := by simpa using hd.le
  refine ⟨U,⟨isOpen_compl_iff.mp ?_,?_⟩,?_,?_⟩
  · exact isOpen_iff_mem_nhds.mpr fun X hx =>
      (local_join X).mono fun Y link hy => hx (push hy link.symm)
  · exact isOpen_iff_mem_nhds.mpr fun X hx =>
      (local_join X).mono fun Y link => push hx link
  · intro Z hZ
    have hzA : f Z ∈ A := by simpa [f] using ha _ hZ 0 hz
    exact ⟨f Z,hzA,short_segment h Z.property.1 Z.property.2 Z.property.2 (by simpa using hd.le)⟩
  · rintro Z hZ ⟨X,hX,γ,hγ⟩
    have hzB : f Z ∈ B := by simpa [f] using hb _ hZ 0 hz
    exact miss ⟨X,hX,f Z,hzB,γ,hγ⟩

theorem separate_slice (ks : IsCompact S) (kr : IsCompact R)
    (us : ∀ P ∈ S, IsUnit P) (ur : ∀ Q ∈ R, IsUnit Q)
    {t l : ℝ} (hl : 0 < l) (hl' : l < 1)
    (miss : ¬ SlicePath (leftDomain S) (rightDomain R) (l * t)) :
    ∃ U : Set {Z : Space m // Z ∈ hull (leftDomain S ∪ rightDomain R) ∧ Z.trace = (t:ℂ)},
      IsClopen U ∧ (∀ Z, Z.val ∈ leftDomain S → Z ∈ U) ∧
        (∀ Z, Z.val ∈ rightDomain R → Z ∉ U) := by
  obtain ⟨C,hC,_,radii⟩ := uniform_radii ks kr us ur
  obtain ⟨ha,hb⟩ := radii l hl hl'
  exact split_reachable (div_pos (sub_pos.mpr hl') hC) ha hb miss

end QuantumSpectral
