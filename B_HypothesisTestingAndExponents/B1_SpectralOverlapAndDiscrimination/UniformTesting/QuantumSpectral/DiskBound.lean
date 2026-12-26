import QuantumSpectral.FiniteDisk
import QuantumSpectral.BlockFactor

/-! Quantitative disk-slice version independent of Shilov. The radius and limit estimates adapt QuantumSpectral.FiniteLower and LimitFormula to finite_disk_cut. -/
noncomputable section
namespace QuantumSpectral.Interpolation
open QuantumSpectral Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}
open scoped Matrix.Norms.Frobenius
open ZeroInterDuality Set
variable {S R : Set (Space m)} {a t c : ℝ} {n : ℕ}

theorem no_disk_poly {A B : Set (Space m)} (p : ¬ DiskCut A B t)
    (ht : 0 < t) {C δ : ℝ} (hc : 0 < C) (hd : 0 < δ)
    (outer : ∀ Z ∈ hull (A ∪ B), ‖Z‖ ≤ C)
    (th : ∀ a : ℝ, 0 < a → a < 1 →
      Thick A a {D | ‖D‖ ≤ (1-a)*δ} ∧ Thick B a {D | ‖D‖ ≤ (1-a)*δ})
    (hn : 0 < n) {b : ℝ} (hb : 0 ≤ b) (de : Decomposes A B n b) :
    t^n ≤ Real.exp (1/2)*(2*meshFactor m C δ n + 2)*b := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let a := (2*(n:ℝ))/(2*n+1)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨l,r⟩ := th a ha ha'
  have h := le_of_not_gt (fun g => p (finite_disk_cut ht hc hd outer ha ha' l r hb de g))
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

def diskRadius (S R : Set (Space m)) (d r : ℝ) : ℝ :=
  sSup (insert 0 {t | 0 < t ∧ ¬ gapAt S R d r t})

theorem no_disk_word (ks : IsCompact S) (kr : IsCompact R)
    (us : ∀ P ∈ S, IsUnit P) (ur : ∀ Q ∈ R, IsUnit Q) (ns : S.Nonempty) (nr : R.Nonempty) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ (n : ℕ), 0 < n → ∀ c : ℝ,
      Allows (leftWords S n) (rightWords R n) c → ∀ t : ℝ, 0 < t →
      (¬ DiskCut (leftDomain S) (rightDomain R) t) →
      t^n ≤ Real.exp (1/2)*(2*meshFactor m C δ n + 2)*Real.sqrt c := by
  obtain ⟨C,hc,outer,th⟩ := uniform_radii ks kr us ur
  refine ⟨C,C⁻¹,hc,inv_pos.mpr hc,?_⟩
  intro n hn c h t ht p
  have de := to_polynomial ns nr h
  exact no_disk_poly p ht hc (inv_pos.mpr hc) outer
    (by simpa only [div_eq_mul_inv] using th) hn (Real.sqrt_nonneg _) de
theorem disk_lower (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosDef) (hr : ∀ Y ∈ R, Y.PosDef) (d r : ℝ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ 0 ≤ diskRadius S R d r ∧
      (∀ t : ℝ, ¬ gapAt S R d r t → t ≤ diskRadius S R d r) ∧
      ∀ n : ℕ, 0 < n →
        (diskRadius S R d r)^(2*n) ≤ Real.exp 1 * (2*meshFactor m C δ n+2)^2 *
          blockLoss S R d r n := by
  obtain ⟨C,δ,hc,hd,bound⟩ := no_disk_word (root_compact d ks hs)
    (root_compact r kr hr) (root_units d hs) (root_units r hr) (ns.image _) (nr.image _)
  let T := insert (0:ℝ) {t | 0 < t ∧ ¬ gapAt S R d r t}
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
    exact bound n hn _ (allows n) _ ht hp
  have bd : BddAbove T := ⟨A 1,fun t h => by simpa using est 1 one_pos t h⟩
  have zero : (0:ℝ) ∈ T := Set.mem_insert _ _
  have lo : 0 ≤ diskRadius S R d r := le_csSup bd zero
  refine ⟨C,δ,hc,hd,lo,fun t p => ?_,?_⟩
  · rcases le_or_gt t 0 with h|h
    · exact h.trans lo
    exact le_csSup bd (Set.mem_insert_of_mem _ ⟨h,p⟩)
  intro n hn
  have high : (diskRadius S R d r)^n ≤ A n :=
    closure_minimal (show T ⊆ {t | t^n ≤ A n} from fun _ h => est n hn _ h)
      (isClosed_le (continuous_id.pow n) continuous_const)
      (csSup_mem_closure ⟨0,zero⟩ bd)
  have z := pow_le_pow_left₀ (pow_nonneg lo n) high 2
  obtain ⟨ok,_⟩ := test_poly (ns.image _) (nr.image _) (allows n)
  unfold A at z
  rw [mul_pow,mul_pow,Real.sq_sqrt ok,← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*(1/2)=1 by norm_num] at z
  rw [Nat.mul_comm 2 n,pow_mul]
  exact z



theorem disk_decompose (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosDef) (hr : ∀ Y ∈ R, Y.PosDef) {d r q : ℝ}
    (h : diskRadius S R d r < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      Decomposes (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R)) n (C*q^n) := by
  obtain ⟨_,_,_,_,lo,all,_⟩ := disk_lower ks kr ns nr hs hr d r
  obtain ⟨t,ht,hq⟩ := exists_between h
  have cut : gapAt S R d r t := by
    by_contra bad
    exact ht.not_ge (all t bad)
  have kl := root_compact d ks hs
  have kt := root_compact r kr hr
  exact radial_decompose kl kt (disk_cut_split (left_compact kl) (right_compact kt) cut)
    (lo.trans_lt ht) hq

open Filter Topology

theorem disk_limit (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosDef) (hr : ∀ Y ∈ R, Y.PosDef) (d r : ℝ) :
    Tendsto (fun n : ℕ => (blockLoss S R d r n)^(1/(n:ℝ))) atTop
      (𝓝 ((diskRadius S R d r)^2)) := by
  obtain ⟨C,δ,hc,hd,lo,_,lower⟩ := disk_lower ks kr ns nr hs hr d r
  have nn := word_loss_positive ks kr ns nr hs hr d r
  apply root_limit _ _ (sq_nonneg _) nn
  · obtain ⟨b,hb,D,up⟩ := mesh_polynomial hc hd m
    refine ⟨b,hb,D,fun n hn => ?_⟩
    rw [← pow_mul]
    exact (lower n hn).trans (mul_le_mul_of_nonneg_right (up n) (nn n))
  intro q hq
  have h := Real.lt_sqrt_of_sq_lt hq
  obtain ⟨b,hb,hp⟩ := disk_decompose ks kr ns nr hs hr h
  refine ⟨4*b^2,by positivity,2*m^2,fun n _ => ?_⟩
  refine (polynomial_upper ns nr hs hr (hp n)).trans_eq ?_
  rw [overhead,mul_pow b,← pow_mul (Real.sqrt q),Nat.mul_comm n 2,pow_mul (Real.sqrt q),
    Real.sq_sqrt ((sq_nonneg _).trans hq.le)]
  ring

end QuantumSpectral.Interpolation
