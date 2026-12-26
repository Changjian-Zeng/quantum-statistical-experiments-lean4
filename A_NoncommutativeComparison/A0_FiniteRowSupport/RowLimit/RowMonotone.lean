import RowScale

noncomputable section
namespace RowCompare
set_option maxHeartbeats 1500000
variable {M : Type*} [Products M]
variable {x y p q d r s e : M}

variable {D : Direction M} (g : ListSpectrum.Tests (sample D))

theorem sector_mono {a b : Sector D} (h : D.R a.val b.val) : g.val a ≤ g.val b :=
  g.property.1.mono h

theorem sector_add (a b : Sector D) : g.val (combine a b) = g.val a + g.val b :=
  g.property.2.2 a b

theorem mix_bound (a b u v : Sector D) {c d : M} (hu : u.val = c*a.val+d)
    (hv : v.val = c*b.val+d) (h : D.R a.val b.val) :
    g.val u ≤ g.val v ∧ g.val v - g.val u ≤ g.val b - g.val a := by
  have h1 : D.R u.val v.val := by
    rw [hu,hv,mul_comm c,mul_comm c]
    exact D.laws.offset ((D.laws.scale c).mpr h) d
  refine ⟨sector_mono g h1,?_⟩
  have h2 : D.R (v.val * a.val) (u.val * b.val) := by
    rw [hv,hu,add_mul,add_mul,mul_right_comm c]
    exact sum_order D.laws (D.laws.refl _) (order_product D.laws (D.laws.refl _) h)
  have e := sector_mono g (a := combine v a) (b := combine u b) h2
  rw [sector_add,sector_add] at e
  linarith

theorem mix_mono (a b u v : Sector D) {c d : M} (hu : u.val = c*a.val+d)
    (hv : v.val = c*b.val+d) (h : g.val a ≤ g.val b) :
    g.val u ≤ g.val v ∧ g.val v - g.val u ≤ g.val b - g.val a := by
  rcases D.complete a.val b.val with e|e
  · exact mix_bound g a b u v hu hv e
  obtain ⟨_,h1⟩ := mix_bound g b a v u hv hu e
  have h2 := sector_mono g (a := b) (b := a) e
  constructor <;> linarith [(mix_bound g b a v u hv hu e).1]

theorem mix_equal (a b u v : Sector D) {c d : M} (hu : u.val = c*a.val+d)
    (hv : v.val = c*b.val+d) (h : g.val a = g.val b) : g.val u = g.val v :=
  le_antisymm (mix_mono g a b u v hu hv h.le).1 (mix_mono g b a v u hv hu h.ge).1

theorem strict_direction {R : M → M → Prop} (l : Law R) (h : R 1 x)
    (hy : ∃ k : ℕ, R y (x^k)) {n m : ℕ} (bad : ¬ R (y^m) (x^n)) : ¬ R x 1 := by
  intro e
  obtain ⟨k,hk⟩ := hy
  have a := l.trans hk (order_power l e k)
  rw [one_pow] at a
  have b := order_power l a m
  have c := order_power l h n
  rw [one_pow] at b c
  exact bad (l.trans b c)

theorem direction {R : M → M → Prop} (l : Compatible R) (h : R 1 x)
    (hy : ∃ k : ℕ, R y (x^k)) {n m : ℕ} (bad : ¬ cancel R (y^m) (x^n)) :
    ∃ D : Direction M, D.U = x ∧ R ≤ D.R ∧ ¬ D.R (y^m) (x^n) := by
  obtain ⟨S,k,e,ne,t⟩ := compare_total l bad
  obtain ⟨w,hw⟩ := hy
  have s := strict_direction k (e _ _ h) ⟨w,e _ _ hw⟩ ne
  exact ⟨⟨S,x,k,t,e _ _ h,s⟩,rfl,e,ne⟩

end RowCompare

#print axioms RowCompare.sector_mono
#print axioms RowCompare.sector_add
#print axioms RowCompare.mix_bound
#print axioms RowCompare.mix_mono
#print axioms RowCompare.mix_equal
#print axioms RowCompare.strict_direction
#print axioms RowCompare.direction
