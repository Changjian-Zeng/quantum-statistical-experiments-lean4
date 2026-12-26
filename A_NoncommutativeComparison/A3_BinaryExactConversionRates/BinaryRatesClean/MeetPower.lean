import KrausInverse

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed JointGrid
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I G E : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype E] {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {K : E → Matrix G I ℂ}
    {s : ℝ}

theorem line_power (u : Charts Z) (v : Charts B) (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (B i)) (hk : ∑ e, (K e)ᴴ * K e = 1)
    (hb : ∀ i, ∑ e, K e * Z i * (K e)ᴴ = B i) (i : Fin 2) (e : E)
    (hs : 0 < s) (hu : s < 1) :
    (atAnglePower (u.X i) (2 * s)).PosDef ∧
    lineKraus u v K i e * atAnglePower (u.X i) (2 * s) * (lineKraus u v K i e)ᴴ ≤
      atAnglePower (v.X i) (2 * s) ∧
    (lineKraus u v K i e)ᴴ * atAnglePower (v.X i) (-2 * s) * lineKraus u v K i e ≤
      atAnglePower (u.X i) (-2 * s) := by
  obtain ⟨a, ha⟩ := single_floor (hz i)
  obtain ⟨b, hb'⟩ := single_floor (hy i)
  obtain ⟨U, fu, x, P, p, pt, _⟩ := u.spectrum hz i ha
  obtain ⟨V, fv, y, Q, q, qt, _⟩ := v.spectrum hy i hb'
  obtain ⟨l, m⟩ := line_contract u v hz hy hk hb i e
  obtain ⟨eu, pu, iu⟩ := angle_fraction p pt (u.state hz i).1 s
  obtain ⟨ev, pv, iv⟩ := angle_fraction q qt (v.state hy i).1 s
  have h := line_fraction p q pt qt l m hs hu
  rw [← eu, ← ev] at h
  refine ⟨pu, h, ?_⟩
  rw [← iv, ← iu]
  exact kraus_inverse pu pv h

theorem meet_power (u : Charts Z) (v : Charts B) (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (B i)) (hk : ∑ e, (K e)ᴴ * K e = 1)
    (hb : ∀ i, ∑ e, K e * Z i * (K e)ᴴ = B i) (i : Fin 2) (e : E)
    (hs : 0 < s) (hu : s < 1) :
    (meetKraus u v K e)ᴴ * v.form i s * meetKraus u v K e ≤ u.form i s := by
  have a := (line_power u v hz hy hk hb i e hs hu).2.2
  have h := (Matrix.le_iff.mp a).conjTranspose_mul_mul_same (u.J i)
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.le_iff] at h
  have link := (line_kraus u v hz hy hk hb i).1 e
  have starLink : (u.J i)ᴴ * (lineKraus u v K i e)ᴴ =
      (meetKraus u v K e)ᴴ * (v.J i)ᴴ := by
    rw [← conjTranspose_mul, link, conjTranspose_mul]
  rw [← Matrix.mul_assoc (u.J i)ᴴ, ← Matrix.mul_assoc (u.J i)ᴴ, starLink,
    Matrix.mul_assoc _ (lineKraus u v K i e), link] at h
  simpa only [Charts.form, Matrix.mul_assoc] using h

theorem meet_inverse (u : Charts Z) (v : Charts B) (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (B i)) (hk : ∑ e, (K e)ᴴ * K e = 1)
    (hb : ∀ i, ∑ e, K e * Z i * (K e)ᴴ = B i) (i : Fin 2) (e : E)
    (hs : 0 < s) (hu : s < 1) :
    meetKraus u v K e * (u.form i s)⁻¹ * (meetKraus u v K e)ᴴ ≤ (v.form i s)⁻¹ := by
  have h := kraus_inverse (L := (meetKraus u v K e)ᴴ)
    (chart_definite v hy i s) (chart_definite u hz i s)
    (by rw [conjTranspose_conjTranspose]; exact meet_power u v hz hy hk hb i e hs hu)
  rwa [conjTranspose_conjTranspose] at h

end ArcOrder
#print axioms ArcOrder.line_power
#print axioms ArcOrder.meet_power
#print axioms ArcOrder.meet_inverse
