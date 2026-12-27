import NcDecodeIso
import NcDecodeEnv

namespace NoncommutingTargetRates
open Matrix Finset BlockDiagMemory

variable {m l : ℕ} {U Q D : Type}
variable [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]

local notation "R" => Register m l Q
local notation "W" => Fin m → U ⊕ Q
local notation "H" => Fin m → U
local notation "E" => Fin l → U
local notation "F" => Fin l → U ⊕ Q
local notation "S" => Sparse m l U Q

scoped notation "WideDecode" => (fun {U : Type} (Q : Type) [Fintype U] [Fintype Q]
    [DecidableEq U] [DecidableEq Q] (m l : ℕ) (h : U) =>
  TapeCP (BMat (fun x : (Fin m → U ⊕ Q) × Register m l Q =>
    sparseExtend (Sum.inl h) (Prod.snd x) (Prod.fst x))))

theorem wide_decode_block (h : U) (r : R) :
    let Z := BMat (fun w : W => (w,r))
    Zᴴ * (WideDecode Q m l h).krausSum * Z = 1 := by
  let V := BMat (fun x : W × R => sparseExtend (.inl h) x.2 x.1)
  let Z := BMat (fun w : W => (w,r))
  have hh : V * Z = BMat (sparseExtend (.inl h) r) :=
    bmat_comp (fun w : W => (w,r)) (fun x : W × R => sparseExtend (.inl h) x.2 x.1)
  change Zᴴ * (TapeCP V).krausSum * Z = 1
  rw [tape_kraus,show Zᴴ * (Vᴴ * V) * Z = (V * Z)ᴴ * (V * Z) by
    simp only [conjTranspose_mul,Matrix.mul_assoc],hh]
  exact sparse_extend_iso h r

theorem wide_decode_local (h : U) (r : R) (i : Fin (WideDecode Q m l h).krausLen) :
    SlotsOn r.1.val ((WideDecode Q m l h).kraus i * BMat (fun w : W => (w,r))) := by
  let e := (Fintype.equivFin F).symm i
  have he : (WideDecode Q m l h).kraus i * BMat (fun w : W => (w,r)) =
      Matrix.of fun y x => BMat (sparseExtend (.inl h) r) (y,e) x := by
    ext y x
    rw [Matrix.mul_apply]
    simp only [of_apply,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
    rfl
  rw [he]
  exact sparseExtend_local (.inl h) r e

theorem wide_decode_restrict (h : U) (X : Matrix (H × R) (H × R) ℂ) :
    let Z := BMat (Prod.map (fun x : H => (Sum.inl ∘ x : W)) (id : R → R))
    (WideDecode Q m l h).apply (Z * X * Zᴴ) =
      (CPTPMap.ofIsometry (BMat (sparseDecode h : H × R → W × E))
        (sparse_decode_iso h)).apply X := by
  let V := BMat (fun x : W × R => sparseExtend (.inl h) x.2 x.1)
  let Z := BMat (Prod.map (fun x : H => (Sum.inl ∘ x : W)) (id : R → R))
  let T := BMat (sparseDecode h : H × R → W × E)
  let f (e : E) : F := Sum.inl ∘ e
  have hf : Function.Injective f := fun _ _ he =>
    funext fun i => Sum.inl.inj (congrFun he i)
  have hh : V * Z = BMat (Prod.map (id : W → W) f) * T := by
    have he : (fun x : W × R => sparseExtend (.inl h) x.2 x.1) ∘
        Prod.map (fun x : H => (Sum.inl ∘ x : W)) (id : R → R) =
        Prod.map (id : W → W) f ∘ sparseDecode h := funext fun x =>
      sparseExtend_restrict h x.2 x.1
    have hb := congrArg (fun g : H × R → W × F => BMat g) he
    simpa only [V,Z,T,bmat_comp] using hb
  change (TapeCP V).apply (Z * X * Zᴴ) = (TapeCP T).apply X
  rw [tape_restrict,hh,tape_embed T f hf X]

end NoncommutingTargetRates
