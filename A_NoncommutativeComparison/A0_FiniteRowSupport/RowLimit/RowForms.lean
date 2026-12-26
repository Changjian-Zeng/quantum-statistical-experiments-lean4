import ListSpectrum

noncomputable section
namespace RowSpectrum
open QuantumCommon RowLists ListSpectrum
open scoped ENNReal Classical
set_option maxHeartbeats 2000000
variable {T : Type} [Fintype T]

structure Form (X : Table T) (f : Table T → ℝ) : Prop where
  mono : ∀ Z ∈ domain X, ∀ W ∈ domain X, kernel W.row Z.row → f Z ≤ f W
  add : ∀ Z ∈ domain X, ∀ W ∈ domain X, f (tensor Z W) = f Z + f W

theorem form_pos {X : Table T} {f : Table T → ℝ} (hx : shared X) (hf : Form X f)
    {Y : Table T} (hy : Y ∈ domain X) : 0 ≤ f Y := by
  have hv := domain_zero hx
  have he := domain_tensor hx hv hv
  have h := hf.mono _ he _ hv (show point (tensor (vac T) (vac T)) ≤ point (vac T)
    by rw [← point_add]; change (0:Classes T)+0 ≤ 0; simp)
  have g := hf.mono _ hv _ he (discard _)
  have k := hf.mono _ hv Y hy (discard _)
  rw [hf.add _ hv _ hv] at h g
  linarith

theorem normalize {X : Table T} {f : Table T → ℝ} (hx : shared X) (hf : Form X f)
    (h : 0 < f X) : Normalized X (fun Z => f Z / f X) :=
  ⟨div_self h.ne',fun _ hy => div_nonneg (form_pos hx hf hy) h.le,
    fun _ hy _ hz g => div_le_div_of_nonneg_right (hf.mono _ hy _ hz g) h.le,
    fun _ hy _ hz => by rw [hf.add _ hy _ hz,add_div]⟩

omit [Fintype T] in
theorem push_sum {A B : Type} [Fintype A] [Fintype B] {K : B → A → ℝ}
    (s : ∀ a, ∑ b, K b a = 1) (f : A → ℝ) :
    ∑ b, ∑ a, K b a * f a = ∑ a, f a := by
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,s,one_mul]

omit [Fintype T] in
theorem push_pos {X Y : Table T} {K : Y.I → X.I → ℝ} (hK : ∀ b a, 0 ≤ K b a)
    (r : ∀ t b, ∑ a, K b a * X.row t a = Y.row t b)
    {a : X.I} {b : Y.I} (hk : 0 < K b a) {t : T} (hx : 0 < X.row t a) :
    0 < Y.row t b := by
  rw [← r]
  exact (mul_pos hk hx).trans_le (Finset.single_le_sum
    (f := fun j => K b j * X.row t j) (fun j _ => mul_nonneg (hK _ _) (X.nonneg _ _))
      (Finset.mem_univ a))

omit [Fintype T] in
theorem tensor_sum (X Y : Table T) (f : (tensor X Y).I → ℝ) :
    ∑ p, f p = ∑ a : X.I, ∑ b : Y.I, f (a,b) :=
  Fintype.sum_prod_type (fun p : X.I × Y.I => f p)

end RowSpectrum

#print axioms RowSpectrum.tensor_sum

#print axioms RowSpectrum.Form
#print axioms RowSpectrum.form_pos
#print axioms RowSpectrum.normalize
#print axioms RowSpectrum.push_sum
#print axioms RowSpectrum.push_pos
