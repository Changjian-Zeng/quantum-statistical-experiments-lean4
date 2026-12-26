import QuantumCommon.WinBase

namespace QuantumCommon.WinTen

/- Cubic forms in two barycentric coordinates. -/
structure Cubic where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def Cubic.lt (s t : Cubic) : Bool :=
  decide (s.a < t.a) && decide (s.b < t.b) &&
  decide (s.c < t.c) && decide (s.d < t.d)

def Cubic.plus (s t : Cubic) : Cubic :=
  ⟨s.a + t.a, s.b + t.b, s.c + t.c, s.d + t.d⟩

def triple (a b c d e f : ℕ) : Cubic :=
  ⟨a*c*e, b*c*e + a*d*e + a*c*f, a*d*f + b*c*f + b*d*e, b*d*f⟩

/- Endpoints have denominator 8192, the ratio has denominator 2000.
   Intercepts include a shift by 32. Both slopes and both shifted
   intercepts have common denominator n. -/
structure Row where
  l : ℕ
  r : ℕ
  z : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  h : ℕ
  n : ℕ

def geom (z : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => 2000 * (geom z i + z^i)

def mass (t : Row) (j : ℕ) := t.n * 2000^j

def bound (t : Row) (i j : ℕ) : Cubic :=
  let p := 2^i
  triple (t.c * 2000^j + t.d * geom t.z j)
    (t.e * 2000^j + t.h * geom t.z j)
    (8192 + p*t.l) (8192 + p*t.r)
    (8192 + 16*p*t.l) (8192 + 16*p*t.r)

def actual (t : Row) (i j : ℕ) : Cubic :=
  let p := 2^i
  let a := 8192 + p*t.l
  let b := 8192 + p*t.r
  let c := 8192 + 16*p*t.l
  let d := 8192 + 16*p*t.r
  let m := mass t j
  (triple (32*m) (32*m) a b c d).plus
    (triple (m*p*8192) (m*p*8192) (c+16*a) (d+16*b) 1 1)

def test (t : Row) (i : ℕ) : Bool :=
  (bound t i i).lt (actual t i i) &&
    (actual t i (i+1)).lt (bound t i (i+1))

def tests (t : Row) : ℕ → Bool
  | 0 => true
  | i+1 => test t i && tests t i

def valid (t : Row) : Bool :=
  decide (t.l < t.r) && decide (1000 ≤ t.z) && decide (t.z ≤ 4000) &&
  decide (0 < t.n) && decide (0 < t.d) && decide (0 < t.h) && tests t 11

end QuantumCommon.WinTen
