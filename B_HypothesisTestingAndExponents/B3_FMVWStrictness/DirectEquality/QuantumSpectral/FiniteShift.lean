import QuantumSpectral.PolyWord
import QuantumSpectral.Mesh
import Mathlib.Tactic.Linarith
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open scoped Topology

theorem Poly.cont {f : Space m → ℂ} (hf : Poly f) : Continuous f := by
  induction hf with
  | const => exact continuous_const
  | entry i j => exact (continuous_apply j).comp (continuous_apply i)
  | add _ _ l r => exact l.add r
  | mul _ _ l r => exact l.mul r

variable {A B W : Set (Space m)} {a t b : ℝ} {x y : Space m}
    {f g : Space m → ℂ} {n : ℕ}

theorem shift_bound (ha : Thick A a W) (hb : Thick B a W) (hz : (0 : Space m) ∈ W)
    (hf : Poly f) (sum : ∀ Z, f Z + g Z = Z.trace ^ n)
    (cf : ∀ Z ∈ A, ‖f Z‖ ≤ b) (cg : ∀ Z ∈ B, ‖g Z‖ ≤ b)
    (hx : x ∈ hull (A ∪ B)) (he : x.trace = y.trace)
    (hd : (a:ℂ) • (y - x) ∈ W) :
    ‖f ((a:ℂ) • y) - f ((a:ℂ) • x)‖ ≤ 2 * b := by
  let D := (a:ℂ) • (y - x)
  have zero : D.trace = 0 := by unfold D; rw [trace_smul,trace_sub,he,sub_self,smul_zero]
  have bound (Z : Space m) (hZ : Z ∈ A ∪ B) :
      ‖f ((a:ℂ) • Z + D) - f ((a:ℂ) • Z + 0)‖ ≤ 2 * b := by
    rcases hZ with hZ | hZ
    · rw [two_mul]
      exact (norm_sub_le _ _).trans
        (add_le_add (cf _ (ha Z hZ _ hd)) (cf _ (ha Z hZ _ hz)))
    have eq : f ((a:ℂ) • Z + D) - f ((a:ℂ) • Z + 0) =
        g ((a:ℂ) • Z + 0) - g ((a:ℂ) • Z + D) := by
      rw [sub_eq_sub_iff_add_eq_add,sum,add_comm (g _),sum,trace_add,zero,add_zero,add_zero]
    rw [eq,two_mul]
    exact (norm_sub_le _ _).trans
      (add_le_add (cg _ (hb Z hZ _ hz)) (cg _ (hb Z hZ _ hd)))
  have h := hx _ ((hf.affine a D).sub (hf.affine a 0)) _ bound
  have e : (a:ℂ) • x + D = (a:ℂ) • y := by
    unfold D
    rw [smul_sub,add_comm,sub_add_cancel]
  simpa only [add_zero,e] using h

theorem endpoint_bound (γ : Path x y) (hx : x ∈ A) (hy : y ∈ B)
    (hγ : ∀ s, (γ s).trace = (t:ℂ)) (ht : 0 ≤ t) (hp : 0 ≤ a)
    (ha : Thick A a W) (hb : Thick B a W) (hz : (0 : Space m) ∈ W)
    (sum : ∀ Z, f Z + g Z = Z.trace ^ n)
    (cf : ∀ Z ∈ A, ‖f Z‖ ≤ b) (cg : ∀ Z ∈ B, ‖g Z‖ ≤ b) :
    (a*t)^n ≤ ‖f ((a:ℂ) • γ 1) - f ((a:ℂ) • γ 0)‖ + 2*b := by
  have l : ‖f ((a:ℂ) • γ 0)‖ ≤ b := by simpa using cf _ (ha _ hx 0 hz)
  have r : ‖g ((a:ℂ) • γ 1)‖ ≤ b := by simpa using cg _ (hb _ hy 0 hz)
  have e : (a*t)^n = ‖f ((a:ℂ) • γ 1) + g ((a:ℂ) • γ 1)‖ := by
    rw [sum,trace_smul,hγ,norm_pow,norm_smul,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg hp,Real.norm_of_nonneg ht]
  rw [e]
  exact (norm_add_le _ _).trans (by linarith [norm_sub_norm_le (f ((a:ℂ) • γ 1)) (f ((a:ℂ) • γ 0))])

theorem path_polynomial (p : SlicePath A B t) (ht : 0 ≤ t) (hp : 0 ≤ a)
    (hw : W ∈ 𝓝 (0 : Space m)) (ha : Thick A a W) (hb : Thick B a W) :
    ∃ N : ℕ, ∀ (n : ℕ) (f g : Space m → ℂ) (b : ℝ), 0 ≤ b → Poly f →
      (∀ Z, f Z + g Z = Z.trace ^ n) → (∀ Z ∈ A, ‖f Z‖ ≤ b) → (∀ Z ∈ B, ‖g Z‖ ≤ b) →
      (a*t)^n ≤ (2*N+2)*b := by
  obtain ⟨x,hx,y,hy,γ,hγ⟩ := p
  obtain ⟨N,mesh⟩ := path_oscillation γ hw a
  refine ⟨N,?_⟩
  intro n f g b h0 hf sum cf cg
  have hz := mem_of_mem_nhds hw
  have h := mesh (fun s => f ((a:ℂ) • γ s)) (2*b) (by positivity) fun s u hd =>
    shift_bound ha hb hz hf sum cf cg (hγ s).1 ((hγ s).2.trans (hγ u).2.symm) hd
  have j := endpoint_bound γ hx hy (fun s => (hγ s).2) ht hp ha hb hz sum cf cg
  linarith

end QuantumSpectral
