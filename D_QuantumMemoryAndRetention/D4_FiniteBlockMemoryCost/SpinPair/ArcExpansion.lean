import ArcLogResponse

noncomputable section
namespace ArcDifferential
open Real Filter Topology Set AngleContact FactorialRemainder
set_option maxHeartbeats 1200000

structure Expansion where
  domain : Coord → Prop
  stable : ∀ {p}, domain p → ∀ d, ∀ᶠ a : ℝ in 𝓝 0, domain (p+a • d)
  val : Coord → ℝ
  one : Coord → Coord → ℝ
  two : Coord → Coord → Coord → ℝ
  three : Coord → Coord → Coord → Coord → ℝ
  dx : ∀ {p}, domain p → ∀ d, HasDerivAt (fun a : ℝ => val (p+a • d)) (one d p) 0
  dy : ∀ {p}, domain p → ∀ d e, HasDerivAt (fun a : ℝ => one d (p+a • e)) (two d e p) 0
  dz : ∀ {p}, domain p → ∀ d e f, HasDerivAt (fun a : ℝ => two d e (p+a • f)) (three d e f p) 0

namespace Expansion

def add (A B : Expansion) : Expansion where
  domain p := A.domain p ∧ B.domain p
  stable hp d := (A.stable hp.1 d).and (B.stable hp.2 d)
  val p := A.val p + B.val p
  one d p := A.one d p + B.one d p
  two d e p := A.two d e p + B.two d e p
  three d e f p := A.three d e f p + B.three d e f p
  dx hp d := (A.dx hp.1 d).add (B.dx hp.2 d)
  dy hp d e := (A.dy hp.1 d e).add (B.dy hp.2 d e)
  dz hp d e f := (A.dz hp.1 d e f).add (B.dz hp.2 d e f)

def scale (c : ℝ) (A : Expansion) : Expansion where
  domain := A.domain
  stable := A.stable
  val p := c * A.val p
  one d p := c * A.one d p
  two d e p := c * A.two d e p
  three d e f p := c * A.three d e f p
  dx hp d := (A.dx hp d).const_mul c
  dy hp d e := (A.dy hp d e).const_mul c
  dz hp d e f := (A.dz hp d e f).const_mul c

def constant (c : ℝ) : Expansion where
  domain _ := True
  stable _ _ := Eventually.of_forall fun _ => trivial
  val _ := c
  one _ _ := 0
  two _ _ _ := 0
  three _ _ _ _ := 0
  dx _ _ := hasDerivAt_const _ _
  dy _ _ _ := hasDerivAt_const _ _
  dz _ _ _ _ := hasDerivAt_const _ _

variable {A : Expansion} {F : Coord → ℝ} {p : Coord}

theorem first (eq : ∀ x, A.domain x → F x = A.val x) (h : A.domain p) (d : Coord) :
    HasDerivAt (fun a : ℝ => F (p+a • d)) (A.one d p) 0 :=
  (A.dx h d).congr_of_eventuallyEq ((A.stable h d).mono fun _ hx => eq _ hx)

theorem second (eq : ∀ x, A.domain x → F x = A.val x) (h : A.domain p) (d e : Coord) :
    HasDerivAt (fun a : ℝ => D F d (p+a • e)) (A.two d e p) 0 :=
  (A.dy h d e).congr_of_eventuallyEq ((A.stable h e).mono fun _ hx => (first eq hx d).deriv)

theorem third (eq : ∀ x, A.domain x → F x = A.val x) (h : A.domain p) (d e f : Coord) :
    HasDerivAt (fun a : ℝ => D (D F d) e (p+a • f)) (A.three d e f p) 0 :=
  (A.dz h d e f).congr_of_eventuallyEq
    ((A.stable h f).mono fun _ hx => (second eq hx d e).deriv)

end Expansion

def m₁ (x : ℝ) := log x + 1/(2*x) - 1/(12*x^2)
def m₂ (x : ℝ) := 1/x - 1/(2*x^2) + 1/(6*x^3)
def m₃ (x : ℝ) := -(1/x^2) + 1/x^3 - 1/(2*x^4)

theorem first_main {x : ℝ} (hx : 0 < x) : HasDerivAt mainTerm (m₁ x) x := by
  have i := hasDerivAt_id' x
  have u := ((i.add_const (1/2)).mul (i.log hx.ne')).sub i
  have v := (hasDerivAt_const x (1:ℝ)).div (i.const_mul 12) (by positivity)
  convert! u.add v using 1
  unfold m₁
  field_simp
  ring

theorem second_main {x : ℝ} (hx : 0 < x) : HasDerivAt m₁ (m₂ x) x := by
  have i := hasDerivAt_id' x
  have k := hasDerivAt_const x (1:ℝ)
  have u := (i.log hx.ne').add (k.div (i.const_mul 2) (by positivity))
  have v := k.div ((i.pow 2).const_mul 12) (by simp only [Pi.pow_apply]; positivity)
  convert! u.sub v using 1
  unfold m₂
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem third_main {x : ℝ} (hx : 0 < x) : HasDerivAt m₂ (m₃ x) x := by
  have i := hasDerivAt_id' x
  have k := hasDerivAt_const x (1:ℝ)
  have u := (k.div i hx.ne').sub (k.div ((i.pow 2).const_mul 2) (by simp only [Pi.pow_apply]; positivity))
  have v := k.div ((i.pow 3).const_mul 6) (by simp only [Pi.pow_apply]; positivity)
  convert! u.add v using 1
  unfold m₃
  simp only [Pi.pow_apply]
  field_simp
  ring

abbrev Form := Coord →ₗ[ℝ] ℝ

def point (t k : ℝ) (L : Form) (x : Coord) := k + L x/t

theorem point_deriv (t k : ℝ) (L : Form) (x d : Coord) :
    HasDerivAt (fun a : ℝ => point t k L (x+a • d)) (L d/t) 0 := by
  simp only [point,map_add,map_smul,smul_eq_mul]
  simpa using ((((hasDerivAt_id' (0:ℝ)).mul_const (L d)).const_add (L x)).div_const t).const_add k

def atom (t k b : ℝ) (L : Form) : Expansion where
  domain p := 0 < point t k L p
  stable {p} hp d := (point_deriv t k L p d).continuousAt.eventually
    (lt_mem_nhds (by simpa using hp))
  val p := mainTerm (point t k L p) - point t 0 L p * log b
  one d p := (m₁ (point t k L p) - log b) * (L d/t)
  two d e p := m₂ (point t k L p) * (L e/t) * (L d/t)
  three d e f p := m₃ (point t k L p) * (L f/t) * (L e/t) * (L d/t)
  dx {p} hp d := by
    have a := (first_main hp).comp_of_eq (0:ℝ) (point_deriv t k L p d) (by simp)
    convert! a.sub ((point_deriv t 0 L p d).mul_const (log b)) using 1
    ring
  dy {p} hp d e := by
    have a := (second_main hp).comp_of_eq (0:ℝ) (point_deriv t k L p e) (by simp)
    exact (a.sub_const _).mul_const _
  dz {p} hp d e f := by
    have a := (third_main hp).comp_of_eq (0:ℝ) (point_deriv t k L p f) (by simp)
    exact (a.mul_const _).mul_const _

end ArcDifferential

