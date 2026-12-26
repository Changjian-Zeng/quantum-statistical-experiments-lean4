import SaddleNeighborhood
import ArcCells

noncomputable section
namespace SaddleResponse
open Real Filter Topology AngleContact Set RatioSegment
open ArcDifferential (Coord D line ei ej direction crossDir Node)
set_option maxHeartbeats 1500000

def Data.node (p : Data) (r : ℝ) : Node := ⟨p.c,p.s,r,p.t,p.H,p.y⟩

def Data.loc (p : Data) (h x y : ℝ) : Coord :=
  ((h-p.H)*p.t,(x-p.H*p.x)*p.t,(y-p.H*p.y)*p.t)

def Data.L (p : Data) (θ : ℝ) : Field3 :=
  fun h x y => p.full θ (p.loc h x y)

def Data.F (p : Data) (θ : ℝ) : Field3 :=
  fun h x y => p.t * D (p.full θ) ei (p.loc h x y)

def Data.G (p : Data) (θ : ℝ) : Field3 :=
  fun h x y => p.t * D (p.full θ) ej (p.loc h x y)

def Data.J (p : Data) (θ : ℝ) : Field3 :=
  fun h x y => p.t^2 * D (D (p.full θ) ei) ej (p.loc h x y)

variable {p : Data} {θ : ℝ}

theorem Data.actual (ht : 0 < p.t) (θ h x y : ℝ) :
    p.L θ h x y = log (AngleLocal.model p.c p.s p.R h x y θ) := by
  simp [L,full,model,Data.h,Data.i,Data.j,loc,mul_div_cancel_right₀ _ ht.ne']

theorem Active.deriv₁ (e : Active p θ) {x : Coord} (hx : p.regular θ x) (d : Coord) :
    HasDerivAt (fun a : ℝ => p.full θ (x+a • d)) (D (p.full θ) d x) 0 := by
  have h := e.first hx d
  exact h.differentiableAt.hasDerivAt

theorem Active.deriv₂ (e : Active p θ) {x : Coord} (hx : p.regular θ x) (d f : Coord) :
    HasDerivAt (fun a : ℝ => D (p.full θ) d (x+a • f)) (D (D (p.full θ) d) f x) 0 :=
  (e.second hx d f).differentiableAt.hasDerivAt

theorem Active.deriv₃ (e : Active p θ) {x : Coord} (hx : p.regular θ x) (d f g : Coord) :
    HasDerivAt (fun a : ℝ => D (D (p.full θ) d) f (x+a • g))
      (D (D (D (p.full θ) d) f) g x) 0 :=
  (e.third hx d f g).differentiableAt.hasDerivAt

theorem Active.partials (e : Active p θ) {h x y : ℝ} (hx : p.regular θ (p.loc h x y)) :
    Partials (p.L θ) (p.F θ) (p.G θ) (p.J θ) h x y := by
  have a (b : ℝ) : p.loc h b y = p.loc h x y + ((b-x)*p.t) • ei := by
    ext <;> simp [Data.loc,ei]
    ring
  have c (b : ℝ) : p.loc h x b = p.loc h x y + ((b-y)*p.t) • ej := by
    ext <;> simp [Data.loc,ej]
    ring
  refine ⟨line x p.t a (e.deriv₁ hx ei),line y p.t c (e.deriv₁ hx ej),?_⟩
  have u := (line y p.t c (e.deriv₂ hx ei ej)).const_mul p.t
  rw [← mul_assoc,← pow_two] at u
  exact u

variable {I : Type}

def track (p : Data) (h k : ℝ) (u v : I → ℝ) (i : I) (x y d s : ℝ) :=
  p.loc (h+s/d*(k-h)) (x+s/d*u i) (y+s/d*v i)

def crossTrack (p : Data) (k : ℝ) (u v : I → ℝ) (i j : I) (x y w s : ℝ) :=
  p.loc k (x+u j+s/w*(u i-u j)) (y+v j+s/w*(v i-v j))

theorem track_line (p : Data) (h k : ℝ) (u v : I → ℝ) (i : I) (x y d s b : ℝ) :
    track p h k u v i x y d b =
      track p h k u v i x y d s + ((b-s)*p.t) • direction h k u v i d := by
  ext <;> simp [track,Data.loc,direction] <;> ring

theorem cross_line (p : Data) (k : ℝ) (u v : I → ℝ) (i j : I) (x y w s b : ℝ) :
    crossTrack p k u v i j x y w b =
      crossTrack p k u v i j x y w s + ((b-s)*p.t) • crossDir u v i j w := by
  ext <;> simp [crossTrack,Data.loc,crossDir] <;> ring

theorem Active.along (e : Active p θ) {h k : ℝ} {u v : I → ℝ} {i : I} {x y d s : ℝ}
    (hx : p.regular θ (track p h k u v i x y d s)) :
    let P := track p h k u v i x y d s
    let V := direction h k u v i d
    HasDerivAt (RatioSegment.along (p.L θ) h k u v i x y d)
      (p.t * D (p.full θ) V P) s ∧
    HasDerivAt (RatioSegment.along (p.F θ) h k u v i x y d)
      (p.t^2 * D (D (p.full θ) ei) V P) s ∧
    HasDerivAt (RatioSegment.along (p.G θ) h k u v i x y d)
      (p.t^2 * D (D (p.full θ) ej) V P) s ∧
    HasDerivAt (RatioSegment.along (p.J θ) h k u v i x y d)
      (p.t^3 * D (D (D (p.full θ) ei) ej) V P) s := by
  have l := track_line p h k u v i x y d s
  let V := direction h k u v i d
  have a := (line s p.t l (e.deriv₂ hx ei V)).const_mul p.t
  have b := (line s p.t l (e.deriv₂ hx ej V)).const_mul p.t
  have c := (line s p.t l (e.deriv₃ hx ei ej V)).const_mul (p.t^2)
  rw [← mul_assoc,← pow_two] at a b
  rw [← mul_assoc,← pow_succ] at c
  exact ⟨line s p.t l (e.deriv₁ hx V),a,b,c⟩

theorem Active.across (e : Active p θ) {k : ℝ} {u v : I → ℝ} {i j : I} {x y w s : ℝ}
    (hx : p.regular θ (crossTrack p k u v i j x y w s)) :
    let P := crossTrack p k u v i j x y w s
    let V := crossDir u v i j w
    HasDerivAt (betweenShifts (p.F θ) k u v i j x y w)
      (p.t^2 * D (D (p.full θ) ei) V P) s ∧
    HasDerivAt (betweenShifts (p.G θ) k u v i j x y w)
      (p.t^2 * D (D (p.full θ) ej) V P) s := by
  have l := cross_line p k u v i j x y w s
  let V := crossDir u v i j w
  have a := (line s p.t l (e.deriv₂ hx ei V)).const_mul p.t
  have b := (line s p.t l (e.deriv₂ hx ej V)).const_mul p.t
  rw [← mul_assoc,← pow_two] at a b
  exact ⟨a,b⟩

end SaddleResponse
