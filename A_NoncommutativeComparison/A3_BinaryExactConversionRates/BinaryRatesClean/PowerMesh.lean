import OpenMesh
noncomputable section
namespace WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 3000000
open scoped Matrix.Norms.L2Operator
open MeasureTheory
variable {I U L : Type} [Fintype I] [DecidableEq I] [Fintype U] [Fintype L]
    {P : U → Sq I} {Q : L → Sq I} {x : U → ℝ} {y : L → ℝ}

variable {V : Type} [Fintype V] {R : V → Sq I} {z : V → ℝ} {s h D : ℝ}

omit [DecidableEq I] [Fintype I] in
theorem expo_shift (P : U → Sq I) (x : U → ℝ) (s d : ℝ) :
    expo P (fun i => x i-d) s = exp (-s*d) • expo P x s := by
  rw [expo,expo,binEval,binEval,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul,← exp_add,show s*(x i-d) = -s*d + s*x i by ring]

theorem inner_mesh (hp : 0 < h) (r : ProjectionFamily R)
    (q : ∀ j, 0 ≤ Q j) (qt : ∑ j, Q j = 1) (e : expo Q y h ≤ expo R z h)
    (hs : 0 < s) (sl : s < h) : Both R Q z y s := by
  have a : s/h ∈ Set.Ioo (0:ℝ) 1 := ⟨div_pos hs hp,(div_lt_one hp).mpr sl⟩
  have c := fractional_order (x := fun i => exp (h*z i)) (y := fun j => exp (h*y j))
    r (fun j => (q j).posSemidef) qt (fun _ => exp_pos _) (fun _ => exp_pos _) e a
  have eq (u : ℝ) : exp (h*u) ^ (s/h) = exp (s*u) := by
    rw [rpow_def_of_pos (exp_pos _),log_exp]
    congr 1
    field_simp
  simp only [eq] at c
  refine ⟨c,?_⟩
  have b := inverse_order (x := fun i => exp (s*z i)) (y := fun j => exp (s*y j))
    r (fun j => (q j).posSemidef) qt (fun _ => exp_pos _) (fun _ => exp_pos _) c
  simpa only [expo,neg_mul,exp_neg] using b

def SourceControl (P : U → Sq I) (x : U → ℝ) (h D : ℝ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (R : V → Sq I) (z : V → ℝ), ProjectionFamily R ∧
    expo P x h ≤ expo R z h ∧ ∀ s : ℝ, 0 < s → s < h → Both P R x (fun i => z i-D) s

theorem grid_to_powers (hp : 0 < h) (hu : h < 1)
    (p : ∀ i, 0 ≤ P i) (q : ∀ j, 0 ≤ Q j) (qt : ∑ j, Q j = 1)
    (px : ∀ i, 0 ≤ x i) (yd : ∀ j, h*y j ≤ D) (dp : 0 ≤ D)
    (src : SourceControl P x h D) (mesh : ∀ w ∈ nodes h, Both P Q x y w)
    (hs : 0 < s) (hl : s ≤ 1) : Both P Q x (fun j => y j-D) s := by
  rcases le_or_gt h s with e|e
  · exact outer_mesh hp hu p q px yd dp mesh e hl
  obtain ⟨V,fv,R,z,r,up,small⟩ := src
  have atH := (mesh h ⟨0,by simp,hu⟩).1
  have k := inner_mesh hp r q qt (atH.trans up) hs e
  obtain ⟨u,v⟩ := small s hs e
  rw [expo_shift] at u v
  unfold Both
  rw [expo_shift,expo_shift]
  exact ⟨(smul_le_smul_of_nonneg_left k.1 (exp_pos _).le).trans u,
    v.trans (smul_le_smul_of_nonneg_left k.2 (exp_pos _).le)⟩

omit [Fintype I] [DecidableEq I] in
theorem expo_label (P : U → Sq I) (x : U → ℝ) (hx : ∀ i, 0 < x i) (t s : ℝ) :
    expo P (label x t) s = exp (-s*t) • powerSum P x s := by
  rw [expo,binEval,powerSum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul,rpow_def_of_pos (hx i),← exp_add,label]
  congr 2
  ring

theorem signed_order {t : ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j)
    (h : ∀ u : ℝ, 0 < u → u ≤ 1 → Both P Q (label x 0) (label y t) u)
    (s : ℝ) (hs : s ∈ Set.Icc (-1:ℝ) 1) (ne : s ≠ 0) :
    0 ≤ (s⁻¹:ℝ) • (powerSum P x s - exp (-s*t) • powerSum Q y s) := by
  rw [← expo_label Q y hy t s]
  have a := expo_label P x hx 0 s
  rw [mul_zero,exp_zero,one_smul] at a
  rw [← a]
  rcases ne.lt_or_gt with l|l
  · have k := (h (-s) (neg_pos.mpr l) (by linarith [hs.1])).2
    rw [neg_neg] at k
    have b := smul_nonneg (neg_nonneg.mpr (inv_nonpos.mpr l.le)) (sub_nonneg.mpr k)
    rwa [neg_smul,← smul_neg, neg_sub] at b
  · exact smul_nonneg (inv_pos.mpr l).le (sub_nonneg.mpr (h s l hs.2).1)

end WindowBridge
#print axioms WindowBridge.expo_shift
#print axioms WindowBridge.inner_mesh
#print axioms WindowBridge.SourceControl
#print axioms WindowBridge.grid_to_powers
#print axioms WindowBridge.expo_label
#print axioms WindowBridge.signed_order
