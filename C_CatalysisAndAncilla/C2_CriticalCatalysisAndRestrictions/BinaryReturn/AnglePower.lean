import AngleTransport
import AngleCap
import AngleScore

noncomputable section
namespace AngleExtension
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture FlagPowers Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1750000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {S T U V G H : Matrix O O ℂ} {s C : ℝ}

variable {Z P Q : Matrix O O ℂ} {β : Option ℝ} {F : Signal O}

theorem power_bound (hx : X.PosSemidef) (hy : Y.PosSemidef) (tx : X.trace = 1) (tv : V.trace = 1)
    (f : Factors (U+V) Z S G) (g : Factors V V T H)
    (p : 0 ≤ s) (q : s < 1) (j : F ∈ sectionSet X Y S T s C)
    (w : ∀ x, F x = character β ‖x.val‖ • F 1) :
    Bound X Y (U+V) V (Gᴴ*(F 1).1*G) (Hᴴ*(F 1).2*H) (character β) s C := by
  intro R fr x y u v K l r nz m _ hu hv n k tp a b
  let src : Disk := ⟨_,nz,m⟩
  let dst (i) : Disk := ⟨_,n i,k i⟩
  choose A ha aa va using fun i => f.read (F 1).1 (hu i) (a i)
  choose B hb bb vb using fun i => g.read (F 1).2 (hv i) (b i)
  have h₁ := (j.1 1).1.posSemidef.conjTranspose_mul_mul_same G
  have h₂ := (j.1 1).2.posSemidef.conjTranspose_mul_mul_same H
  refine optimize p q
    (fun i => value_pos h₁ ((hx.kronecker
      (posSemidef_vecMulVec_self_star x)).mul_mul_conjTranspose_same _))
    (fun i => value_pos h₂ ((hy.kronecker
      (posSemidef_vecMulVec_self_star y)).mul_mul_conjTranspose_same _))
    (fun i => (character_normal β).positive _ (norm_pos_iff.mpr (n i)) (k i)) ?_
  intro d
  let t : Trial X Y S T := ⟨R,Unit × (Unit ⊕ I × Bool),src,dst,d,A,B,ha,hb,
    fun c => transported hx hy tx tv x y u v K l r hu hv tp a b _ _ aa bb c src dst rfl
      (fun _ => rfl)⟩
  have z := j.2.2 t
  rw [flow_apply,sub_nonneg] at z
  have e : mass src F = character β ‖rayInner x y‖ := by
    calc
      _ = mass 1 (character β ‖src.val‖ • F) := by
        rw [mass_apply,mass_apply,w src]; rfl
      _ = _ := by rw [map_smul,j.2.1,smul_eq_mul,mul_one]
  refine le_trans (le_of_eq ?_) (z.trans (le_of_eq ?_))
  · change _ = C * mass src F
    rw [e,mul_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  change exp (s*d i) * ((F (dst i)).1 * A i).trace.re +
    exp ((s-1)*d i) * ((F (dst i)).2 * B i).trace.re = _
  rw [w (dst i),Prod.smul_fst,Prod.smul_snd,scalar_trace,scalar_trace,va,vb]
  unfold dst
  dsimp only
  ring

theorem impossible_power (hx : X.PosSemidef) (hy : Y.PosSemidef) (e : Exclusive X Y)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tv : V.trace = 1)
    (a : Comparison X Y U V) {d : ℝ} (hd : 0 < d) (hd' : d < 1)
    (f : Factors (U+V) (blend d U V) S G) (g : Factors V V T H)
    (p : 0 ≤ s) (q : s < 1) (c : 1 < C)
    {M : ℝ} (b : Controls X Y S T s C M) :
    ¬ (sectionSet X Y S T s C).Nonempty := by
  intro h
  obtain ⟨F,j,β,w⟩ := singular_signal b h
  have u := (j.1 1).1.posSemidef
  have v := (j.1 1).2.posSemidef
  have l := u.conjTranspose_mul_mul_same G
  have r := v.conjTranspose_mul_mul_same H
  have k := (limited_iff hx hy (hu.add hv) hv l r q).mpr (power_bound hx hy tx tv f g p q j w)
  have x := a β s C _ _ l r p q k
  have y := upper_reset hx hy e tx ty hu hv tv (character_normal β) l r p q k
  have z := (add_le_add (f.bound u) (g.bound v)).trans_eq j.2.1
  rw [mixture_trace] at z
  linarith only [z,c,mul_le_mul_of_nonneg_left x (sub_pos.mpr hd').le,
    mul_le_mul_of_nonneg_left y hd.le]

end AngleExtension
