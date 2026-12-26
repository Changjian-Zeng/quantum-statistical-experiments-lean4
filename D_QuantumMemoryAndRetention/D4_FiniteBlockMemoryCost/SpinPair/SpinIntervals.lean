import SpinShift
import SpinUniform
import SpinDepth
import SpinRadii
import SpinWidths
import SpinWindow

noncomputable section
namespace SpinLattice
open Real QuantumCommon SpinGrouped AngleContact
set_option maxHeartbeats 2100000

variable {n m h k w : ℕ} {p q c s u v ℓ a b r L η δ R ρ : ℝ}

def Ordered {E : ℝ} (e : Cut n p E) :=
  ∀ j, ∃ start : ℕ, start ≤ n-2*j.val ∧ e.count j ≤ start+1 ∧
    ∀ i, (e.point j i).val = start-i.val

theorem clip (n : ℕ) (p E z x ρ : ℝ) : ∃ e : Cut n p E, Inner e z x ρ ∧ Ordered e := by
  obtain ⟨e,t,g,h,k,l⟩ := interval_cut n p E
    (fun j => |blockFraction (n:=n) j-z|<ρ) (x-ρ) (x+ρ)
  refine ⟨e,?_,fun j => ⟨t j,h j,k j,l j⟩⟩
  intro b i
  rw [g,levelFraction]
  exact and_congr_right fun _ => by
    rw [abs_lt]
    constructor
    · rintro ⟨l,r,f⟩
      exact ⟨⟨by linarith,by linarith⟩,f⟩
    · rintro ⟨⟨l,r⟩,f⟩
      exact ⟨by linarith,by linarith,f⟩

def Coordinates (c s x y r ρ δ η : ℝ) :=
  ∀ X₁ Y₁ : ℝ, |X₁-x| < ρ → |Y₁-y| < ρ →
    ∃ t, |t-r| ≤ δ ∧ X₁ = X t ∧ Y c s t = contactArc c s X₁ ∧ Y c s t-Y₁ < η

theorem points (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (h : arcTie p q c s u v ℓ a b r) (hn : 0 < n) (j : Block n)
    (e : Cut n p (bandLevel p q s a b r ℓ)) (f : Cut n q (bandLevel p q s a b r ℓ))
    (ei : Inner e r (u^2) ρ) (fi : Inner f r ((s*v-c*u)^2) ρ)
    (U : Bounds (n-2*j.val) k (e.count j) w) (V : Bounds (n-2*j.val) k (f.count j) w)
    (eu : ⇑(e.point j) = U.line.src) (fv : ⇑(f.point j) = V.line.src)
    (coord : Coordinates c s (u^2) ((s*v-c*u)^2) R ρ δ η)
    (hL : 0 < L) (cube : L^3 = ((n-2*j.val:ℕ):ℝ))
    (tle : 4*(a+b)*log ((n:ℝ)+1) ≤ η*L) :
    LocalPoints U V n c s R (min ℓ 1) η δ L := by
  intro i l
  let i₀ : Fin (e.count j) := ⟨0,Fin.pos i⟩
  let l₀ : Fin (f.count j) := ⟨0,Fin.pos l⟩
  have x := ((ei j _).mp ⟨i,rfl⟩).2.1
  have y := ((fi j _).mp ⟨l,rfl⟩).2.1
  obtain ⟨t,ht,tx,ty,hz⟩ := coord _ _ x y
  have a₁ : (e.point j i).val+i.val=(e.point j i₀).val := by
    rw [eu]
    change U.start-i.val+i.val=U.start-0
    have := U.low
    omega
  have b₁ : (f.point j l).val+l.val=(f.point j l₀).val := by
    rw [fv]
    change V.start-l.val+l.val=V.start-0
    have := V.low
    omega
  refine ⟨t,levelFraction j (f.point j l),ht,?_,?_,?_,hz⟩
  · rw [← tx,(level_fraction _ _).2,eu]
    exact (U.initial_val i).symm
  · rw [(level_fraction _ _).2,fv]
    exact (V.initial_val l).symm
  rw [ty]
  exact depth hp hp' hq hq' h hn j _ _ _ _ _ _ a₁ b₁
    (e.valid j i₀) (f.valid j l₀) hL cube tle

theorem scaled_block (hn : 0 < n) (hmn : m ≤ n) (j : Block n) :
    ∃ t : Block m, t.val = ⌊(m:ℝ)*((j.val:ℝ)/n)⌋₊ ∧
      ((n-2*j.val:ℕ):ℝ)-((n-m:ℕ):ℝ) ≤ ((m-2*t.val:ℕ):ℝ) := by
  let x : spinSpace n := place j ⟨0,by omega⟩
  have e : rescale n m j.val ≤ j.val := by
    have h : (m:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hmn)
    exact Nat.cast_le.mp (show (rescale n m j.val:ℝ) ≤ j.val by
      linarith [(rescale_fraction n m j.val).1,mul_le_mul_of_nonneg_right h
        (Nat.cast_nonneg (α:=ℝ) j.val)])
  refine ⟨(scale m x).1,rfl,?_⟩
  have r : (scale m x).1.val ≤ j.val := e
  rw [sub_le_iff_le_add]
  exact_mod_cast (show n-2*j.val ≤ m-2*(scale m x).1.val + (n-m) by omega)

end SpinLattice
