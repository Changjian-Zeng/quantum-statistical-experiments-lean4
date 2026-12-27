import Mathlib

namespace ArithmeticCriticalObstruction
open Filter Topology

def Preserves (S : Set ℝ) {A : Type} [CommRing A] (f : A →+* ℝ) (g : ℕ → A →+* ℝ) :=
  ∀ c ∈ S, ∃ a, f a = c ∧ ∀ n, g n a = c

theorem polynomial_constants {σ : Type} (p : MvPolynomial σ ℝ) :
    ∃ S : Set ℝ, S.Finite ∧
    ∀ {A : Type} [CommRing A] (f : A →+* ℝ) (g : ℕ → A →+* ℝ),
      Preserves S f g → ∀ a : σ → A, ∃ b, f b = MvPolynomial.eval (f ∘ a) p ∧
        ∀ n, g n b = MvPolynomial.eval (g n ∘ a) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨{c}, Set.finite_singleton _, ?_⟩
    intro A _ f g hc a
    simpa only [MvPolynomial.eval_C] using hc c rfl
  | add p q hp hq =>
    obtain ⟨S,hs,H⟩ := hp
    obtain ⟨T,ht,K⟩ := hq
    refine ⟨S ∪ T,hs.union ht,?_⟩
    intro A _ f g h a
    obtain ⟨b,hb,hb'⟩ := H f g (fun c hc => h c (Or.inl hc)) a
    obtain ⟨d,hd,hd'⟩ := K f g (fun c hc => h c (Or.inr hc)) a
    exact ⟨b+d,by rw [map_add,hb,hd,map_add],fun n => by rw [map_add,hb',hd',map_add]⟩
  | mul_X p i hp =>
    obtain ⟨S,hs,H⟩ := hp
    refine ⟨S,hs,?_⟩
    intro A _ f g h a
    obtain ⟨b,hb,hb'⟩ := H f g h a
    exact ⟨b * a i,by rw [map_mul,hb,map_mul,MvPolynomial.eval_X]; rfl,
      fun n => by rw [map_mul,hb',map_mul,MvPolynomial.eval_X]; rfl⟩

def Specializes (S : Set ℝ) (x : ℝ) (xs : ℕ → ℝ) (T : Finset ℝ) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (f : A →+* ℝ) (g : ℕ → A →+* ℝ),
    Preserves S f g ∧ (∃ a, f a = x ∧ ∀ n, g n a = xs n) ∧
    (∀ c ∈ T, ∃ b, f b = c) ∧
    (∀ a, Tendsto (fun n => g n a) atTop (𝓝 (f a))) ∧
    (∀ a, f a = 0 → ∀ᶠ n in atTop, g n a = 0)

theorem sign_limit {x : ℝ} {xs : ℕ → ℝ} (h : Tendsto xs atTop (𝓝 x))
    (hz : x = 0 → ∀ᶠ n in atTop, xs n = 0) :
    ∀ᶠ n in atTop, SignType.sign (xs n) = SignType.sign x := by
  rcases lt_trichotomy x 0 with ha|ha|ha
  · filter_upwards [h.eventually (gt_mem_nhds ha)] with n hn
    exact (sign_neg hn).trans (sign_neg ha).symm
  · filter_upwards [hz ha] with n hn
    rw [hn,ha]
  filter_upwards [h.eventually (lt_mem_nhds ha)] with n hn
  exact (sign_pos hn).trans (sign_pos ha).symm

def Certifies {k l : ℕ} (p : Fin l → MvPolynomial (Fin (k+1)) ℝ)
    (r : (Fin l → SignType) → Prop) (x : ℝ) : Prop :=
  ∃ a : Fin (k+1) → ℝ, a 0 = x ∧ r (fun j => SignType.sign (MvPolynomial.eval a (p j)))

end ArithmeticCriticalObstruction

