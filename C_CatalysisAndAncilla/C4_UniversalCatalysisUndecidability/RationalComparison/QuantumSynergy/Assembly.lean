import QuantumSynergy.Represented
import QuantumSynergy.ExactLDL
import QuantumSynergy.SixCode
import QuantumSynergy.WordCode

namespace QuantumSynergy
open MultiHypCatalysis Matrix
variable {s m n p : ℕ}

abbrev Size (s : ℕ) := 144*s+10
abbrev Ambient (s : ℕ) := 4*Size s
abbrev Input := (List (Bool × Bool)) × (List (Bool × Bool))
def asWord (x : Input) : WordPair := (FreeGroup.mk x.1,FreeGroup.mk x.2)

noncomputable def extendQ (A : Matrix (Fin n) (Fin m) ℚ) :=
  A.map fun x => (x:ℂ)

theorem extend_mul (A : Matrix (Fin n) (Fin m) ℚ) (B : Matrix (Fin m) (Fin p) ℚ) :
    extendQ (A * B) = extendQ A * extendQ B := by
  ext i j
  simp [extendQ,Matrix.mul_apply]

theorem extend_transpose (A : Matrix (Fin n) (Fin m) ℚ) :
    extendQ A.transpose = (extendQ A)ᴴ := by
  ext i j
  simp [extendQ]

def assemble (s : ℕ) (W : Matrix (Fin (Ambient s)) (Fin (Size s)) ℚ) :
    Table 6 (Ambient s) :=
  fun i => ((1:ℚ) / widthCode s i) • (W * projCode s i * W.transpose)

theorem assembled_eq (s : ℕ) (W : Matrix (Fin (Ambient s)) (Fin (Size s)) ℚ) :
    interpret (assemble s W) =
      RectExp (extendQ W) (sixBlockProj s) (fun i => (1:ℝ) / blockDim s i) := by
  funext i
  have ep : extendQ (projCode s i) = sixBlockProj s i := projCode_correct s i
  change extendQ (((1:ℚ) / widthCode s i) • (W * projCode s i * W.transpose)) = _
  rw [widthCode_eq, show extendQ (((1:ℚ) / blockDim s i) • (W * projCode s i * W.transpose)) =
    ((1:ℂ)/blockDim s i) • extendQ (W * projCode s i * W.transpose) by
      ext; simp [extendQ]]
  rw [extend_mul,extend_mul,extend_transpose,ep]
  simp [RectExp]

def codeGram (g : Fin s → Matrix (Fin 6) (Fin 6) ℚ) (x : Input) :=
  sixCode g (wordCode x.1 x.2)

noncomputable def wordGram (g : Fin s → WordPair) (x : Input) : Matrix (Fin (Size s)) (Fin (Size s)) ℚ :=
  codeGram (fun i => (f2ProdToSO6 (g i)).mat) x

theorem wordGram_spec (g : Fin s → WordPair) (x : Input) :
    extendQ (wordGram g x) = (sixBlockGramReal (fun i => f2ProdToSO6Real (g i))
      (f2ProdToSO6Real (asWord x))).map Complex.ofReal := by
  unfold wordGram codeGram
  rw [word_eval]
  exact sixCode_correct (fun i => f2ProdToSO6 (g i)) (f2ProdToSO6 (asWord x))

theorem wordGram_pd (hs : 1 ≤ s) (g : Fin s → WordPair) (x : Input) :
    IsPD (extendQ (wordGram g x)) := by
  rw [wordGram_spec]
  exact isPD_sixBlockGram hs _ _

theorem assembly (hs : 1 ≤ s) (g : Fin s → WordPair) (x : Input)
    (W : Matrix (Fin (Ambient s)) (Fin (Size s)) ℚ)
    (eq : W.transpose * W = wordGram g x) :
    Represents (interpret (assemble s W)) (catalystOfF2ProdWord hs g (asWord x)) := by
  refine ⟨table_rational _,?_⟩
  rw [assembled_eq]
  have hg := congrArg extendQ eq
  rw [extend_mul,extend_transpose,wordGram_spec] at hg
  exact block_language hs _ _ _ (by unfold Ambient Size; omega) hg

def concreteTable (g : Fin s → Matrix (Fin 6) (Fin 6) ℚ) (x : Input) : Table 6 (Ambient s) :=
  assemble s (frameCode (codeGram g x))

theorem concrete_spec (hs : 1 ≤ s) (g : Fin s → WordPair) (x : Input) :
    Represents (interpret (concreteTable (fun i => (f2ProdToSO6 (g i)).mat) x)) (catalystOfF2ProdWord hs g (asWord x)) :=
  assembly hs g x _ (frameCode_correct _ (wordGram_pd hs g x))

end QuantumSynergy
