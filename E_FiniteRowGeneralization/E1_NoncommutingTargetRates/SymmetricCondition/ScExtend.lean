import ScDivision

namespace SymmetricCondition
open Finset MvPolynomial
variable {σ T : Type}
local notation "Poly" => MvPolynomial σ ℂ

theorem mass_pow {B : ℝ} (hB : 0 ≤ B) (p : Poly) (n : ℕ) :
    Mass (Scale B) (p ^ n) ≤ Mass (Scale B) p ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, mass_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (mass_product (scale_nn hB) (scale_mul B) _ _).trans
      (mul_le_mul_of_nonneg_right ih (mass_nonneg (scale_nn hB) _))

theorem mass_prod {ι : Type} {B : ℝ} (hB : 0 ≤ B) (s : Finset ι) (f : ι → Poly) :
    Mass (Scale B) (∏ i ∈ s, f i) ≤ ∏ i ∈ s, Mass (Scale B) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, prod_empty, mass_one]
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (mass_product (scale_nn hB) (scale_mul B) _ _).trans
      (mul_le_mul_of_nonneg_left ih (mass_nonneg (scale_nn hB) _))

theorem mass_const (B : ℝ) (c : ℂ) : Mass (Scale B) (C c : Poly) = ‖c‖ := by
  rw [C_apply,mass_single]
  simp

theorem mass_mapped_term (φ : Poly →ₐ[ℂ] Poly) {B D : ℝ} (hB : 0 ≤ B)
    (hD : ∀ i, Mass (Scale B) (φ (X i)) ≤ D) (a : σ →₀ ℕ) (c : ℂ) :
    Mass (Scale B) (φ (monomial a c)) ≤ ‖c‖ * Scale D a := by
  have hc : φ (C c) = C c := φ.commutes c
  rw [monomial_eq, map_mul, hc]
  refine (mass_product (scale_nn hB) (scale_mul B) _ _).trans ?_
  rw [mass_const]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  simp only [Finsupp.prod,map_prod,map_pow]
  refine (mass_prod hB _ _).trans ?_
  dsimp only
  rw [Finsupp.degree_apply, ← prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => mass_nonneg (scale_nn hB) _) fun i _ => ?_
  exact (mass_pow hB _ _).trans (pow_le_pow_left₀ (mass_nonneg (scale_nn hB) _) (hD i) _)

variable [Fintype σ]

theorem mass_substitution (φ : Poly →ₐ[ℂ] Poly) (B : ℝ) (hB : 0 ≤ B) :
    ∃ D : ℝ, B ≤ D ∧ ∀ p : Poly, Mass (Scale B) (φ p) ≤ Mass (Scale D) p := by
  obtain ⟨M,hM⟩ := (Set.finite_range fun i => Mass (Scale B) (φ (X i))).bddAbove
  refine ⟨max B M,le_max_left _ _,fun p => ?_⟩
  conv_lhs => rw [p.as_sum,map_sum]
  refine (mass_sum (scale_nn hB) _ _).trans ?_
  exact sum_le_sum fun _ _ => mass_mapped_term φ hB
    (fun i => (hM (Set.mem_range_self i)).trans (le_max_right _ _)) _ _

theorem extension_bound {a b c d A C : ℝ} (hA : 1 ≤ A)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (ha : a ≤ C * d) (hb : b ≤ A * (c + a)) :
    a + b ≤ max A ((1 + A) * C) * (c+d) := by
  calc
    a + b ≤ a + A * (c + a) := add_le_add le_rfl hb
    _ = A * c + (1 + A) * a := by ring
    _ ≤ A * c + (1 + A) * (C * d) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left ha (by linarith))
    _ ≤ _ := by
      rw [← mul_assoc, mul_add (max _ _)]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hc)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hd)

theorem scaled_extension (φ : T → Poly →ₐ[ℂ] Poly) (hφ : ∀ i p, φ i (φ i p) = φ i p)
    (s : Finset T) (B : ℝ) (hB : 1 ≤ B) :
    ∃ A D : ℝ, 1 ≤ A ∧ B ≤ D ∧ ∀ p, ∃ q, (∀ i ∈ s, φ i q = φ i p) ∧
      Mass (Scale B) q ≤ A * ∑ i ∈ s, Mass (Scale D) (φ i p) := by
  classical
  induction s using Finset.induction_on generalizing B with
  | empty => exact ⟨1,B,le_rfl,le_rfl,fun _ => ⟨0,by simp,by simp⟩⟩
  | @insert j s hj ih =>
    let I := ⨅ i ∈ s, RingHom.ker (φ i)
    let J := RingHom.ker (φ j)
    obtain ⟨A,D,hA,hD,h⟩ := split_mass I J B hB
    have hD' : 0 ≤ D := by linarith
    obtain ⟨F,hF,hsub⟩ := mass_substitution (φ j) D hD'
    obtain ⟨C,E,hC,hE,hq⟩ := ih F (hB.trans (hD.trans hF))
    have hDE := hF.trans hE
    have hE' := hD'.trans hDE
    refine ⟨max A ((1+A)*C),E,hA.trans (le_max_left _ _),hD.trans hDE,fun p => ?_⟩
    obtain ⟨q,hq',hq''⟩ := hq p
    have hp : φ j (p-q) ∈ I ⊔ J := by
      refine Submodule.mem_sup.mpr ⟨p-q,?_,φ j (p-q) - (p-q),?_,by abel⟩
      · exact Ideal.mem_iInf.mpr fun i => Ideal.mem_iInf.mpr fun hi =>
          RingHom.mem_ker.mpr (by rw [map_sub,hq' i hi,sub_self])
      · exact RingHom.mem_ker.mpr (by rw [map_sub,hφ,sub_self])
    obtain ⟨r,hr,hr',hr''⟩ := h _ hp
    refine ⟨q+r,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · have he := RingHom.mem_ker.mp hr'
        rw [map_sub,hφ,map_sub] at he
        rw [map_add,← sub_eq_zero.mp he]
        abel
      · have ht := RingHom.mem_ker.mp (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hr i) hi)
        rw [map_add,ht,add_zero,hq' i hi]
    have hqB : Mass (Scale B) q ≤ Mass (Scale F) q :=
      mass_scale (by linarith) (hD.trans hF) q
    have hrB : Mass (Scale B) r ≤ A *
        (Mass (Scale E) (φ j p) + Mass (Scale F) q) := by
      refine hr''.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      rw [map_sub]
      exact (mass_sub (scale_nn hD') _ _).trans
        (add_le_add (mass_scale hD' hDE _) (hsub q))
    rw [sum_insert hj]
    refine (mass_add (scale_nn (by linarith)) _ _).trans ((add_le_add hqB le_rfl).trans ?_)
    exact extension_bound hA (mass_nonneg (scale_nn hE') _)
      (sum_nonneg fun _ _ => mass_nonneg (scale_nn hE') _) hq'' hrB

theorem joint_extension (φ : T → Poly →ₐ[ℂ] Poly) (hφ : ∀ i p, φ i (φ i p) = φ i p)
    (s : Finset T) :
    ∃ A D : ℝ, 1 ≤ A ∧ 1 ≤ D ∧ ∀ p, ∃ q, (∀ i ∈ s, φ i q = φ i p) ∧
      Mass (Scale 1) q ≤ A * ∑ i ∈ s, Mass (Scale D) (φ i p) :=
  scaled_extension φ hφ s 1 le_rfl

end SymmetricCondition
