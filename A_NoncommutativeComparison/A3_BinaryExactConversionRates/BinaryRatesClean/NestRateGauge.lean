import NestRateDomain

noncomputable section
namespace NestOrder
open scoped ENNReal
open Set
set_option maxHeartbeats 1400000
variable {M : Type*} [AddCommMonoid M]

variable {P : Law M} {x y u : M}

structure Gauge (P : Law M) (f : M → ℝ≥0∞) : Prop where
  empty : f 0 = 0
  sum : ∀ x y, f (x+y) = f x + f y
  mono : ∀ {x y}, P x y → f y ≤ f x

theorem Gauge.many {f : M → ℝ≥0∞} (h : Gauge P f) (n : ℕ) (x : M) :
    f (n•x) = n * f x := by
  induction n with
  | zero => simp [h.empty]
  | succ n ih => rw [succ_nsmul,h.sum,ih,Nat.cast_succ,add_mul,one_mul]

theorem Gauge.bound {f : M → ℝ≥0∞} (h : Gauge P f) (x y : M) :
    span P x y * f y ≤ f x := by
  simp only [span,ENNReal.iSup_mul,iSup_le_iff]
  intro n hn m g
  have l := h.mono g
  rw [h.many,h.many] at l
  rw [ENNReal.ofReal_div_of_pos (by positivity : 0 < (n:ℝ)),ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast,div_eq_mul_inv,mul_right_comm,← div_eq_mul_inv]
  exact (ENNReal.div_le_iff (by positivity : (n:ℝ≥0∞) ≠ 0) (by simp)).mpr
    (by rwa [mul_comm (f x)])

theorem Process.hereditary (p : Process P) (h : P x y) (a : x ∈ p.domain u) :
    y ∈ p.domain u := by
  obtain ⟨n,e⟩ := a
  exact ⟨n,p.trans e h⟩

theorem Process.factors (p : Process P) (u x y : M) :
    x+y ∈ p.domain u ↔ x ∈ p.domain u ∧ y ∈ p.domain u := by
  refine ⟨fun h => ⟨p.hereditary ?_ h,p.hereditary ?_ h⟩, fun ⟨a,b⟩ => (p.domain u).add_mem a b⟩
  · simpa using p.join (p.refl x) (p.drop y)
  · simpa using p.join (p.drop x) (p.refl y)

open scoped Classical in
def fill (p : Process P) (u : M) (g : p.domain u → ℝ≥0∞) (x : M) : ℝ≥0∞ :=
  if h : x ∈ p.domain u then g ⟨x,h⟩ else ⊤

variable {p : Process P} {g : p.domain u → ℝ≥0∞}

theorem fill_in (g : p.domain u → ℝ≥0∞) (h : x ∈ p.domain u) : fill p u g x = g ⟨x,h⟩ := by
  rw [fill,dite_eq_left h]

theorem fill_out (g : p.domain u → ℝ≥0∞) (h : x ∉ p.domain u) : fill p u g x = ⊤ := by
  rw [fill,dite_eq_right h]

theorem fill_gauge (w : Gauge (p.moves u) g) : Gauge P (fill p u g) := by
  refine ⟨(fill_in g (p.domain u).zero_mem).trans w.empty,?_,?_⟩
  · intro x y
    by_cases a : x ∈ p.domain u
    · by_cases b : y ∈ p.domain u
      · rw [fill_in g ((p.domain u).add_mem a b),fill_in g a,fill_in g b]
        exact w.sum ⟨x,a⟩ ⟨y,b⟩
      · rw [fill_out g (fun h => b ((p.factors u x y).mp h).2),fill_out g b,add_top]
    · rw [fill_out g (fun h => a ((p.factors u x y).mp h).1),fill_out g a,top_add]
  · intro x y h
    by_cases a : x ∈ p.domain u
    · rw [fill_in g a,fill_in g (p.hereditary h a)]
      exact w.mono h
    · rw [fill_out g a]; exact le_top

def readout (k : p.Spectrum u) : M → ℝ≥0∞ := fill p u (fun a => ENNReal.ofReal (k.val a))

theorem readout_law (k : p.Spectrum u) : Gauge P (readout k) := by
  apply fill_gauge
  constructor
  · simpa using congrArg ENNReal.ofReal (read_many k.property 0 0)
  · intro x y
    rw [k.property.2.2.1,ENNReal.ofReal_add (k.property.2.1 _) (k.property.2.1 _)]
  · exact fun h => ENNReal.ofReal_le_ofReal (k.property.2.2.2 _ _ h)

theorem all_exact (p : Process P) (x y : M) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t ≤ span P x y ↔
      ∀ f : M → ℝ≥0∞, Gauge P f → ENNReal.ofReal t * f y ≤ f x := by
  refine ⟨fun h _ g => (mul_le_mul_left h _).trans (g.bound _ _),fun h => ?_⟩
  have a : x ∈ p.domain x := (p.unit x).property
  by_cases b : y ∈ p.domain x
  · refine (p.evaluate x (p.unit x) ⟨y,b⟩ ⟨1,by rw [one_smul]; exact p.refl _⟩ ht).mpr ?_
    intro k
    have e := h _ (readout_law k)
    unfold readout at e
    rw [fill_in _ a,fill_in _ b] at e
    exact e
  · have w : Gauge (p.moves x) (fun _ => 0) := ⟨rfl,fun _ _ => (add_zero _).symm,fun _ => le_rfl⟩
    have q := h _ (fill_gauge w)
    rw [fill_in _ a,fill_out _ b,ENNReal.mul_top (ENNReal.ofReal_pos.mpr ht).ne'] at q
    exact (not_le.mpr ENNReal.zero_lt_top q).elim

end NestOrder
#print axioms NestOrder.Gauge
#print axioms NestOrder.Gauge.many
#print axioms NestOrder.Gauge.bound
#print axioms NestOrder.Process.hereditary
#print axioms NestOrder.Process.factors
#print axioms NestOrder.fill
#print axioms NestOrder.fill_in
#print axioms NestOrder.fill_out
#print axioms NestOrder.fill_gauge
#print axioms NestOrder.readout
#print axioms NestOrder.readout_law
#print axioms NestOrder.all_exact
