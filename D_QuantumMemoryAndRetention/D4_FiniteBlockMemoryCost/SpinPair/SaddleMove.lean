import SaddleComplete

noncomputable section
namespace SaddleResponse
open Real Filter Topology AngleContact Set
open ArcDifferential (Coord Path D)
set_option maxHeartbeats 1800000

def Data.curvatureStep (p : Data) (z : Coord) :=
  1+p.t*((z.1-z.2.2)*P p.c p.s p.R - z.2.2*Q p.c p.s p.R)

def Data.ratioStep (p : Data) (z : Coord) := (√(p.curvatureStep z))⁻¹
def Data.lengthStep (p : Data) (z : Coord) := 1+z.1*p.t*p.loss
def Data.massStep (p : Data) (z : Coord) := p.lengthStep z*(p.ratioStep z)^3

structure Valid (p : Data) (z : Coord) : Prop where
  h : 0 < p.h z
  i : p.i z ∈ Ioo (0:ℝ) (p.h z)
  j : p.j z ∈ Ioo (0:ℝ) (p.h z)
  curvatureStep : 0 < p.curvatureStep z

variable {p : Data} {z : Coord}

theorem Data.h_eq (p : Data) (z : Coord) : p.h z = p.H*p.lengthStep z := by
  have h := p.large
  have t := p.pos
  rw [Data.h,lengthStep,loss,mass]
  field_simp

theorem Valid.pos (e : Valid p z) : 0 < p.ratioStep z :=
  inv_pos.mpr (sqrt_pos.mpr e.curvatureStep)

theorem Valid.scale (e : Valid p z) :
    p.h z * d₂ p.c p.s (p.j z / p.h z) p.R * (p.t*p.ratioStep z)^2 = 1 := by
  have u : p.h z * d₂ p.c p.s (p.j z / p.h z) p.R =
      (p.h z-p.j z)*P p.c p.s p.R - p.j z*Q p.c p.s p.R := by
    rw [d₂]
    field_simp [e.h.ne']
  have a := p.pos
  rw [u,mul_pow,← mul_assoc,Data.ratioStep,inv_pow,sq_sqrt e.curvatureStep.le]
  apply (mul_inv_eq_one₀ e.curvatureStep.ne').mpr
  unfold Data.curvatureStep Data.h Data.j
  have s := p.scale
  unfold d₂ at s
  field_simp
  linear_combination s

def Valid.shift (e : Valid p z) : Data where
  c := p.c
  s := p.s
  R := p.R
  H := p.h z
  x := p.i z / p.h z
  y := p.j z / p.h z
  t := p.t*p.ratioStep z
  inside := p.inside
  large := e.h
  range := ⟨div_nonneg e.j.1.le e.h.le,(div_le_one e.h).mpr e.j.2.le⟩
  pos := mul_pos p.pos e.pos
  scale := e.scale

theorem Valid.mass (e : Valid p z) : e.shift.mass = p.mass * p.massStep z := by
  simp only [Data.mass,shift,Data.h_eq,Data.massStep]
  ring

theorem Valid.drift (e : Valid p z) :
    e.shift.drift = (p.drift + p.coeff z)*p.ratioStep z := by
  have u : p.h z * d₁ p.c p.s (p.i z/p.h z) (p.j z/p.h z) p.R =
      (p.h z-p.j z)*alpha p.c p.s p.R - p.j z*beta p.c p.s p.R - p.i z := by
    rw [d₁]
    field_simp [e.h.ne']
  simp only [Data.drift,shift,u]
  unfold Data.h Data.i Data.j d₁ Data.coeff ArcDifferential.slope AngleDirectional.coefficient
  have t := p.pos
  field_simp
  ring

theorem Valid.model (e : Valid p z) (θ : ℝ) (d : Coord) :
    e.shift.model θ (p.ratioStep z • d) = p.model θ (z+d) := by
  have a := e.pos
  have b := e.h
  have c := p.pos
  have l : p.H+z.1/p.t ≠ 0 := b.ne'
  simp only [Data.model,Data.h,Data.i,Data.j,shift,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,Prod.fst_add,Prod.snd_add,mul_div_cancel₀ _ l]
  congr 1 <;> field_simp <;> ring

def Data.move (p : Data) (z : Coord) : Data := by
  classical
  exact if e : Valid p z then e.shift else p

theorem Valid.move (e : Valid p z) : p.move z = e.shift := by
  simp only [Data.move,dite_eq_left e]

theorem Valid.transport (h : Valid p z) (θ : ℝ) (d e f : Coord) :
    let F := (p.move z).full θ
    let G := p.full θ
    let r := p.ratioStep z
    D F (r • d) 0 = D G d z ∧
    D (D F (r • d)) (r • e) 0 = D (D G d) e z ∧
    D (D (D F (r • d)) (r • e)) (r • f) 0 = D (D (D G d) e) f z := by
  rw [h.move]
  have w (x : Coord) (b : ℝ) (i : Coord) :
      p.ratioStep z • x+b • p.ratioStep z • i = p.ratioStep z • (x+b • i) := by
    rw [smul_add,smul_comm b]
  have a (x : Coord) :
      D (h.shift.full θ) (p.ratioStep z • d) (p.ratioStep z • x) = D (p.full θ) d (z+x) := by
    simp only [D,w,Data.full,h.model,add_assoc]
  have b (x : Coord) :
      D (D (h.shift.full θ) (p.ratioStep z • d)) (p.ratioStep z • e) (p.ratioStep z • x) =
        D (D (p.full θ) d) e (z+x) := by
    change deriv (fun s : ℝ => D _ _ (_+s • p.ratioStep z • e)) 0 =
      deriv (fun s : ℝ => D _ _ (_+s • e)) 0
    simp only [w,a,add_assoc]
  have c (x : Coord) :
      D (D (D (h.shift.full θ) (p.ratioStep z • d)) (p.ratioStep z • e)) (p.ratioStep z • f)
        (p.ratioStep z • x) = D (D (D (p.full θ) d) e) f (z+x) := by
    change deriv (fun s : ℝ => D (D _ _) _ (_+s • p.ratioStep z • f)) 0 =
      deriv (fun s : ℝ => D (D _ _) _ (_+s • f)) 0
    simp only [w,b,add_assoc]
  simpa using And.intro (a 0) (And.intro (b 0) (c 0))

end SaddleResponse

