import QuantumSpectral.UniformSlice
import QuantumSpectral.BlockFactor

noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}
open scoped Matrix.Norms.Frobenius
open ZeroInterDuality Set
variable {S R : Set (Space m)} {a t c : ℝ} {n : ℕ}

theorem uniform_polynomial {A B : Set (Space m)} (p : SlicePath A B t)
    (ht : 0 ≤ t) {C δ : ℝ} (hc : 0 < C) (hd : 0 < δ)
    (outer : ∀ Z ∈ hull (A ∪ B), ‖Z‖ ≤ C)
    (th : ∀ a : ℝ, 0 < a → a < 1 →
      Thick A a {D | ‖D‖ ≤ (1-a)*δ} ∧ Thick B a {D | ‖D‖ ≤ (1-a)*δ})
    (hn : 0 < n) {f g : Space m → ℂ} {b : ℝ} (hb : 0 ≤ b) (hf : Poly f)
    (sum : ∀ Z, f Z + g Z = Z.trace ^ n)
    (cf : ∀ Z ∈ A, ‖f Z‖ ≤ b) (cg : ∀ Z ∈ B, ‖g Z‖ ≤ b) :
    t^n ≤ Real.exp (1/2)*(2*meshFactor m C δ n + 2)*b := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let a := (2*(n:ℝ))/(2*n+1)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨l,r⟩ := th a ha ha'
  have h := uniform_shift p ht hc hd outer ha ha' l r hb hf sum cf cg
  have h1 : 1-a = 1/(2*(n:ℝ)+1) := by unfold a; field_simp; ring
  have rat : 2*C*a/((1-a)*δ) = 4*C*n/δ := by rw [h1]; unfold a; field_simp; ring
  rw [rat] at h
  have inv : (1/(2*(n:ℝ))+1) * a = 1 := by unfold a; field_simp; ring
  have hg : t^n ≤ Real.exp (1/2) * (a*t)^n := by
    calc
      _ = (1/(2*(n:ℝ))+1)^n * (a*t)^n := by rw [← mul_pow,← mul_assoc,inv,one_mul]
      _ ≤ (Real.exp (1/(2*(n:ℝ))))^n * (a*t)^n :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _) (by positivity)
      _ = _ := by rw [← Real.exp_nat_mul,show (n:ℝ)*(1/(2*n))=1/2 by field_simp]
  rw [mul_assoc (Real.exp _)]
  exact hg.trans (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)

def pathRadius (S R : Set (Space m)) (d r : ℝ) : ℝ :=
  sSup (insert 0 {t | 0 < t ∧ pathAt S R d r t})

theorem word_polynomial (ks : IsCompact S) (kr : IsCompact R)
    (us : ∀ P ∈ S, IsUnit P) (ur : ∀ Q ∈ R, IsUnit Q) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ (n : ℕ), 0 < n → ∀ c : ℝ,
      Allows (leftWords S n) (rightWords R n) c → ∀ t : ℝ, 0 ≤ t →
      SlicePath (leftDomain S) (rightDomain R) t →
      t^n ≤ Real.exp (1/2)*(2*meshFactor m C δ n + 2)*Real.sqrt c := by
  obtain ⟨C,hc,outer,th⟩ := uniform_radii ks kr us ur
  refine ⟨C,C⁻¹,hc,inv_pos.mpr hc,?_⟩
  intro n hn c h t ht p
  obtain ⟨_,hx,_,hy,_⟩ := id p
  obtain ⟨P,hp,_⟩ := mem_iUnion₂.mp hx
  obtain ⟨Q,hq,_⟩ := mem_iUnion₂.mp hy
  obtain ⟨_,f,g,hf,_,su,cf,cg⟩ := test_poly ⟨P,hp⟩ ⟨Q,hq⟩ h
  exact uniform_polynomial p ht hc (inv_pos.mpr hc) outer
    (by simpa only [div_eq_mul_inv] using th) hn (Real.sqrt_nonneg _) hf su cf cg

theorem path_lower (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosDef) (hr : ∀ Y ∈ R, Y.PosDef) (d r : ℝ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ 0 ≤ pathRadius S R d r ∧
      (∀ t : ℝ, pathAt S R d r t → t ≤ pathRadius S R d r) ∧
      ∀ n : ℕ, 0 < n →
        (pathRadius S R d r)^(2*n) ≤ Real.exp 1 * (2*meshFactor m C δ n+2)^2 *
          blockLoss S R d r n := by
  obtain ⟨C,δ,hc,hd,bound⟩ := word_polynomial (root_compact d ks hs)
    (root_compact r kr hr) (root_units d hs) (root_units r hr)
  let T := insert (0:ℝ) {t | 0 < t ∧ pathAt S R d r t}
  let A := fun n => Real.exp (1/2)*(2*meshFactor m C δ n+2)*Real.sqrt (blockLoss S R d r n)
  have allows (n : ℕ) : Allows (leftWords (rootAt d '' S) n) (rightWords (rootAt r '' R) n)
      (blockLoss S R d r n) := by
    rw [left_root S hs,right_root R hr]
    exact block_optimal ks kr ns nr hs hr d r n
  have est (n : ℕ) (hn : 0 < n) (t : ℝ) (h : t ∈ T) : t^n ≤ A n := by
    rcases h with h|⟨ht,hp⟩
    · rw [h,zero_pow hn.ne']
      unfold A meshFactor
      positivity
    exact bound n hn _ (allows n) _ ht.le hp
  have bd : BddAbove T := ⟨A 1,fun t h => by simpa using est 1 one_pos t h⟩
  have zero : (0:ℝ) ∈ T := Set.mem_insert _ _
  have lo : 0 ≤ pathRadius S R d r := le_csSup bd zero
  refine ⟨C,δ,hc,hd,lo,fun t p => ?_,?_⟩
  · rcases le_or_gt t 0 with h|h
    · exact h.trans lo
    exact le_csSup bd (Set.mem_insert_of_mem _ ⟨h,p⟩)
  intro n hn
  have high : (pathRadius S R d r)^n ≤ A n :=
    closure_minimal (show T ⊆ {t | t^n ≤ A n} from fun _ h => est n hn _ h)
      (isClosed_le (continuous_id.pow n) continuous_const)
      (csSup_mem_closure ⟨0,zero⟩ bd)
  have z := pow_le_pow_left₀ (pow_nonneg lo n) high 2
  obtain ⟨ok,_⟩ := test_poly (ns.image _) (nr.image _) (allows n)
  unfold A at z
  rw [mul_pow,mul_pow,Real.sq_sqrt ok,← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*(1/2)=1 by norm_num] at z
  rw [Nat.mul_comm 2 n,pow_mul]
  exact z

end QuantumSpectral
