import MeetSample

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed JointGrid SlopeForms
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {I G E L : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype E] {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {K : E → Matrix G I ℂ}

theorem angle_power_one (u : Charts Z) (hz : ∀ i, IsQuantumState (Z i)) (i : Fin 2) :
    (u.X i).PosDef ∧ (u.X i)⁻¹ = atAnglePower (u.X i) (-2 * 1) := by
  obtain ⟨a, ha⟩ := single_floor (hz i)
  obtain ⟨U, fu, x, P, p, pt, _⟩ := u.spectrum hz i ha
  obtain ⟨eq, pos, inv⟩ := angle_fraction p pt (u.state hz i).1 1
  have e : atAnglePower (u.X i) (2 * 1) = u.X i := by
    rw [eq]
    simpa only [binEval, Real.rpow_one, Complex.coe_smul] using p.expand
  rw [e] at pos inv
  exact ⟨pos, inv⟩

theorem meet_power_one (u : Charts Z) (v : Charts B) (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (B i)) (hk : ∑ e, (K e)ᴴ * K e = 1)
    (hb : ∀ i, ∑ e, K e * Z i * (K e)ᴴ = B i) (i : Fin 2) (e : E) :
    (meetKraus u v K e)ᴴ * v.form i 1 * meetKraus u v K e ≤ u.form i 1 := by
  obtain ⟨px, ix⟩ := angle_power_one u hz i
  obtain ⟨py, iy⟩ := angle_power_one v hy i
  have a := kraus_inverse px py (line_contract u v hz hy hk hb i e).2
  rw [ix, iy] at a
  have h := (Matrix.le_iff.mp a).conjTranspose_mul_mul_same (u.J i)
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.le_iff] at h
  have link := (line_kraus u v hz hy hk hb i).1 e
  rw [← Matrix.mul_assoc (u.J i)ᴴ, ← Matrix.mul_assoc (u.J i)ᴴ, ← conjTranspose_mul,
    link, conjTranspose_mul, Matrix.mul_assoc _ (lineKraus u v K i e), link] at h
  simpa only [Charts.form, Matrix.mul_assoc] using h

theorem meet_closed_inverse (u : Charts Z) (v : Charts B) (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (B i)) (hk : ∑ e, (K e)ᴴ * K e = 1)
    (hb : ∀ i, ∑ e, K e * Z i * (K e)ᴴ = B i) (i : Fin 2) (e : E)
    {s : ℝ} (hs : 0 < s) (hu : s ≤ 1) :
    meetKraus u v K e * (u.form i s)⁻¹ * (meetKraus u v K e)ᴴ ≤ (v.form i s)⁻¹ := by
  rcases hu.lt_or_eq with lt | rfl
  · exact meet_inverse u v hz hy hk hb i e hs lt
  have h := kraus_inverse (L := (meetKraus u v K e)ᴴ)
    (chart_definite v hy i 1) (chart_definite u hz i 1)
    (by rw [conjTranspose_conjTranspose]; exact meet_power_one u v hz hy hk hb i e)
  rwa [conjTranspose_conjTranspose] at h

theorem sample_closed_push (u : Charts Z) (v : Charts B) (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (B i)) (hk : ∑ e, (K e)ᴴ * K e = 1)
    (hb : ∀ i, ∑ e, K e * Z i * (K e)ᴴ = B i) (a : L → Fin 2) (s : L → ℝ) (l : L)
    (h : 0 < s l) (g : s l ≤ 1) (k : E) :
    sampleKraus u v hz hy K a s k * ((sample u hz a s).val l ^ 2)⁻¹ *
      (sampleKraus u v hz hy K a s k)ᴴ ≤ ((sample v hy a s).val l ^ 2)⁻¹ := by
  have r := meet_closed_inverse u v hz hy hk hb (a l) k h g
  rw [sample_root u hz, sample_root v hy] at r
  exact r

end ArcOrder
#print axioms ArcOrder.angle_power_one
#print axioms ArcOrder.meet_power_one
#print axioms ArcOrder.meet_closed_inverse
#print axioms ArcOrder.sample_closed_push
