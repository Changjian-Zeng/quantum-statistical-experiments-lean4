import SaddleContact
import ArcExpansion

noncomputable section
namespace SaddleResponse
open Real Filter Topology AngleContact AngleJets Set
open ArcDifferential (Coord)
set_option maxHeartbeats 1600000

def Data.phase (p : Data) (d : Coord) :=
  AngleLocal.phase p.c p.s p.R d.1 d.2.1 d.2.2
def Data.rate (p : Data) (d : Coord) (a : ℝ) : ℂ :=
  Complex.I * (((d.1-d.2.2:ℝ):ℂ)*leftRate p.c p.s p.R a -
    (d.2.2:ℂ)*rightRate p.c p.s p.R a - (d.2.1:ℂ))
def Data.bend (p : Data) (d : Coord) (a : ℝ) : ℂ :=
  Complex.I * (((d.1-d.2.2:ℝ):ℂ)*(Complex.I*leftBend p.c p.s p.R a) -
    (d.2.2:ℂ)*(Complex.I*rightBend p.c p.s p.R a))
def Data.score (p : Data) (d : Coord) (v : ℝ) :=
  (p.phase d (p.t*v)-p.phase d 0)/(p.t:ℂ)
def Data.coeff (p : Data) (d : Coord) := ArcDifferential.slope p.c p.s p.R d

def width (L : ℝ) (d : Coord) := |d.1-d.2.2| * L + |d.2.2| * L + |d.2.1|

variable {p : Data} {a L v : ℝ}

theorem rate_deriv (p : Data) (d : Coord) (ht : |a| < π/2) :
    HasDerivAt (p.phase d) (p.rate d a) a := by
  have x := (left_log p.inside ht).const_mul ((d.1-d.2.2:ℝ):ℂ)
  have y := (right_log p.inside ht).const_mul (d.2.2:ℂ)
  have z := ((angular_unit a).const_add (Real.log p.R:ℂ)).const_mul (d.2.1:ℂ)
  convert! (x.add y).sub z using 1
  unfold Data.rate
  ring

theorem bend_deriv (p : Data) (d : Coord) (ht : |a| < π/2) :
    HasDerivAt (p.rate d) (p.bend d a) a := by
  have x := (left_rate p.inside ht).const_mul ((d.1-d.2.2:ℝ):ℂ)
  have y := (right_rate p.inside ht).const_mul (d.2.2:ℂ)
  exact ((x.sub y).sub_const (d.2.1:ℂ)).const_mul Complex.I

theorem Regular.rate (h : Regular p L) (d : Coord) (ht : |a| < π/2) :
    ‖p.rate d a‖ ≤ width L d := by
  obtain ⟨x,y⟩ := AngleTaylor.rate_bounds p.inside h.left h.right ht
  rw [Data.rate,norm_mul,Complex.norm_I,one_mul]
  apply (norm_sub_le _ _).trans
  apply (add_le_add_left (norm_sub_le _ _) _).trans
  simp only [width,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  gcongr

theorem Regular.bend (h : Regular p L) (d : Coord) (ht : |a| < π/2) :
    ‖p.bend d a‖ ≤ width L d * (1+L) := by
  obtain ⟨x,y⟩ := AngleTaylor.rate_bounds p.inside h.left h.right ht
  have hL := (norm_nonneg _).trans x
  have u : ‖1-leftRate p.c p.s p.R a‖ ≤ 1+L :=
    (norm_sub_le _ _).trans (by rw [norm_one]; gcongr)
  have w : ‖1+rightRate p.c p.s p.R a‖ ≤ 1+L :=
    (norm_add_le _ _).trans (by rw [norm_one]; gcongr)
  rw [Data.bend,norm_mul,Complex.norm_I,one_mul]
  apply (norm_sub_le _ _).trans
  simp only [leftBend,rightBend,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,width]
  rw [add_mul,add_mul]
  apply le_add_of_le_of_nonneg _ (by positivity)
  simp only [mul_assoc]
  gcongr

theorem Regular.coeff (h : Regular p L) (d : Coord) :
    |p.coeff d| ≤ width L d := by
  have a := h.rate d (show |(0:ℝ)| < π/2 by simpa using Real.pi_div_two_pos)
  have b : p.rate d 0 = Complex.I*(p.coeff d:ℂ) := by
    rw [Data.rate,left_zero,right_zero,Data.coeff,ArcDifferential.slope,AngleDirectional.coefficient]
    push_cast
    rfl
  rwa [b,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] at a

theorem transport {f g z : ℝ → ℂ} {t M N : ℝ}
    (df : ∀ u, |u| ≤ |t| → HasDerivAt f (g u) u)
    (dg : ∀ u, |u| ≤ |t| → HasDerivAt g (z u) u)
    (b : ∀ u, |u| ≤ |t| → ‖g u‖ ≤ M) (c : ∀ u, |u| ≤ |t| → ‖z u‖ ≤ N) :
    ‖f t - f 0‖ ≤ M*|t| ∧ ‖f t - f 0 - (t:ℂ)*g 0‖ ≤ N*|t|^2 := by
  have a := (convex_uIcc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (df u (AngleTaylor.radial_bounds hu).1).hasDerivWithinAt)
    (fun u hu => b u (AngleTaylor.radial_bounds hu).1) left_mem_uIcc right_mem_uIcc
  let F := fun u : ℝ => f u + ((t:ℂ)-u)*g u
  let G := fun u : ℝ => ((t:ℂ)-u)*z u
  have d (u : ℝ) (hu : u ∈ uIcc 0 t) : HasDerivWithinAt F (G u) (uIcc 0 t) u := by
    have r : HasDerivAt (fun w : ℝ => (t:ℂ)-w) (-1) u := by
      simpa using! (hasDerivAt_id' u).ofReal_comp.const_sub (t:ℂ)
    have q := (AngleTaylor.radial_bounds hu).1
    apply HasDerivAt.hasDerivWithinAt
    convert! (df u q).add (r.fun_mul (dg u q)) using 1
    unfold G
    ring
  have e (u : ℝ) (hu : u ∈ uIcc 0 t) : ‖G u‖ ≤ |t| *N := by
    unfold G
    rw [norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (AngleTaylor.radial_bounds hu).2 (c u (AngleTaylor.radial_bounds hu).1)
      (norm_nonneg _) (abs_nonneg _)
  have u := (convex_uIcc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    d e left_mem_uIcc right_mem_uIcc
  simp only [F,Complex.ofReal_zero,sub_zero,sub_self,zero_mul,add_zero,Real.norm_eq_abs] at u a
  exact ⟨a,by rw [sub_sub]; exact u.trans_eq (by ring)⟩

theorem Regular.estimate (h : Regular p L) (d : Coord) (ht : |p.t*v| < π/2) :
    ‖p.score d v‖ ≤ width L d * |v| ∧
    ‖p.score d v - (p.coeff d:ℂ) * monomial 1 v‖ ≤ width L d * (1+L) * p.t * |v|^2 := by
  obtain ⟨a,b⟩ := transport (t := p.t*v)
    (fun _ hu => rate_deriv p d (hu.trans_lt ht))
    (fun _ hu => bend_deriv p d (hu.trans_lt ht))
    (fun _ hu => h.rate d (hu.trans_lt ht))
    (fun _ hu => h.bend d (hu.trans_lt ht))
  have k : p.rate d 0 = Complex.I*(p.coeff d:ℂ) := by
    rw [Data.rate,left_zero,right_zero,Data.coeff,ArcDifferential.slope,AngleDirectional.coefficient]
    push_cast
    rfl
  rw [k] at b
  rw [abs_mul,abs_of_pos p.pos] at a b
  have t := p.pos
  constructor
  · rw [Data.score,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos t,div_le_iff₀ t]
    exact a.trans_eq (by ring)
  rw [Data.score,div_sub' (Complex.ofReal_ne_zero.mpr t.ne'),norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos t,div_le_iff₀ t]
  apply le_trans _ (b.trans_eq (by ring))
  apply le_of_eq
  congr 1
  rw [monomial,pow_one]
  push_cast
  ring

end SaddleResponse

