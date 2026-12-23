module

@[expose] public section

/-!
# Pure Computable Coordinate & BSP Certificate Verifier (Mathlib-Free)

This module contains the exact integer arithmetic over `ℤ[τ]` (`τ² = 1 - τ`), cyclotomic points
`QPoint`, the four-part cell generator, and the triangle-leaf Binary Space Partitioning (BSP)
certificate verifier `checkFullDissection`. All comparisons use pure `Bool` primitives (`Nat.beq`,
`Nat.ble`) so kernel `rfl` verification constructs zero intermediate proof terms.
-/

namespace Pentagon

/-- Pure `Bool` test `0 ≤ x` on `Int` (zero proof-term overhead in kernel reduction). -/
def intNonneg : Int → Bool
  | .ofNat _ => true
  | .negSucc _ => false

/-- Pure `Bool` test `x < y` on `Int` via kernel primitive `Nat.ble`. -/
def intLt : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.ble (a + 1) b
  | .negSucc _, .ofNat _ => true
  | .ofNat _, .negSucc _ => false
  | .negSucc a, .negSucc b => Nat.ble (b + 1) a

/-- Pure `Bool` test `x = y` on `Int` via kernel primitive `Nat.beq`. -/
def intEq : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.beq a b
  | .negSucc a, .negSucc b => Nat.beq a b
  | _, _ => false

/-- Element `a + b τ` of `ℤ[τ]`, where `τ = (√5 - 1) / 2` and `τ² = 1 - τ`. -/
structure ZTau where
  a : Int
  b : Int
  deriving DecidableEq, Repr, Inhabited

def ztauEq (x y : ZTau) : Bool :=
  intEq x.a y.a && intEq x.b y.b

namespace ZTau

def zero : ZTau := ⟨0, 0⟩
def one : ZTau := ⟨1, 0⟩
def ofInt (n : Int) : ZTau := ⟨n, 0⟩
def add (x y : ZTau) : ZTau := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : ZTau) : ZTau := ⟨-x.a, -x.b⟩
def sub (x y : ZTau) : ZTau := ⟨x.a - y.a, x.b - y.b⟩
/-- Multiplication in `ℤ[τ]` using `τ² = 1 - τ`. -/
def mul (x y : ZTau) : ZTau :=
  ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩

instance : Zero ZTau := ⟨zero⟩
instance : One ZTau := ⟨one⟩
instance : Add ZTau := ⟨add⟩
instance : Neg ZTau := ⟨neg⟩
instance : Sub ZTau := ⟨sub⟩
instance : Mul ZTau := ⟨mul⟩

/-- Exact strict positivity test for `x = a + b τ`, using `2(a + b τ) = (2a - b) + b √5`. -/
def isPos (x : ZTau) : Bool :=
  let u := 2 * x.a - x.b
  let v := x.b
  if intNonneg u then
    if intNonneg v then
      intLt 0 (u + v)
    else
      intLt (5 * v * v) (u * u)
  else
    if intNonneg v then
      intLt (u * u) (5 * v * v)
    else
      false

/-- Exact non-negativity test for `x = a + b τ`. -/
def isNonneg (x : ZTau) : Bool :=
  ztauEq x 0 || x.isPos

end ZTau

/-- Exact cyclotomic point `(p, q) ∈ ℤ[τ] × ℤ[τ]`, representing `(p + q ζ) / 8`. -/
structure QPoint where
  p : ZTau
  q : ZTau
  deriving DecidableEq, Repr, Inhabited

def qpointEq (u v : QPoint) : Bool :=
  ztauEq u.p v.p && ztauEq u.q v.q

namespace QPoint

def mk4 (a b c d : Int) : QPoint := ⟨⟨a, b⟩, ⟨c, d⟩⟩

instance : Zero QPoint := ⟨⟨0, 0⟩⟩
instance : Add QPoint := ⟨fun u v => ⟨u.p + v.p, u.q + v.q⟩⟩
instance : Neg QPoint := ⟨fun u => ⟨-u.p, -u.q⟩⟩
instance : Sub QPoint := ⟨fun u v => ⟨u.p - v.p, u.q - v.q⟩⟩
instance : SMul ZTau QPoint := ⟨fun c u => ⟨c * u.p, c * u.q⟩⟩
instance : SMul Int QPoint := ⟨fun n u => ⟨ZTau.ofInt n * u.p, ZTau.ofInt n * u.q⟩⟩

end QPoint

/-- Exact 2D determinant in `(1, ζ)` coordinates (up to positive factor `sin(2π/5) / 64`). -/
def qDet (u v : QPoint) : ZTau :=
  u.p * v.q - u.q * v.p

/-- Exact signed orientation of `(a, b, c)` matching `verify.py`'s `det(b - a, c - a)`. -/
def qSide (a b c : QPoint) : ZTau :=
  qDet (b - a) (c - a)

/-- Counterclockwise rotation by `2π/5` (multiplication by `ζ`, using `ζ² = τ ζ - 1`). -/
def qRotate (w : QPoint) : QPoint :=
  ⟨⟨-w.q.a, -w.q.b⟩, ⟨w.p.a + w.q.b, w.p.b + w.q.a - w.q.b⟩⟩

/-- Iterated counterclockwise `2π/5` rotation on `QPoint`. -/
def iterRotate : Nat → QPoint → QPoint
  | 0, w => w
  | n + 1, w => qRotate (iterRotate n w)

/-- Reflection across the real axis (complex conjugation, using `conj(ζ) = τ - ζ`). -/
def qReflect (w : QPoint) : QPoint :=
  ⟨⟨w.p.a + w.q.b, w.p.b + w.q.a - w.q.b⟩, ⟨-w.q.a, -w.q.b⟩⟩

/-- Rotation center `A = (1 + ζ²)/4 = τ ζ / 4` in `1/8`-scaled coordinates: `(0, 0, 0, 2)`. -/
def qCentre : QPoint := QPoint.mk4 0 0 0 2

/-- Counterclockwise rotation by `4π/5` (`144°`) around `A = qCentre`, matching `verify.py`. -/
def qTurn (w : QPoint) : QPoint :=
  qCentre + qRotate (qRotate (w - qCentre))

/-- The four rigid transformations on `QPoint` matching `verify.py`'s `images`. -/
def qTransform (i : Fin 4) (w : QPoint) : QPoint :=
  match i with
  | ⟨0, _⟩ => w
  | ⟨1, _⟩ => qTurn w
  | ⟨2, _⟩ => qReflect w
  | ⟨3, _⟩ => qReflect (qTurn w)

/-- The five vertices of the unit regular pentagon in `QPoint` coordinates. -/
def qPentagon (k : Fin 5) : QPoint :=
  iterRotate k.val (QPoint.mk4 8 0 0 0)

/-- Cyclic edges `(p₀, p₁), (p₁, p₂), ..., (p_{m-1}, p₀)` of a polygon vertex list. -/
def cyclicEdges {α : Type _} : List α → List (α × α)
  | [] => []
  | x :: xs => List.zip (x :: xs) (xs ++ [x])

/-- Doubled signed area in `ZTau` coordinates matching `verify.py`. -/
def qDoubledArea (poly : List QPoint) : ZTau :=
  (cyclicEdges poly).foldl (fun acc e => acc + qDet e.1 e.2) 0

/-- Orientation-normalized cell polygon matching `verify.py`: reverses after reflections. -/
def orientCell (poly : List QPoint) : List QPoint :=
  let area := qDoubledArea poly
  if (!area.isNonneg) then poly.reverse else poly

/-- Simple structural list lookup avoiding Fin/GetElem boilerplate in kernel reduction. -/
def nthOpt {α : Type _} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nthOpt xs n

/-- Structural enumeration `[(n, x₀), (n+1, x₁), ...]`. -/
def enumerateFrom {α : Type _} : Nat → List α → List (Nat × α)
  | _, [] => []
  | n, x :: xs => (n, x) :: enumerateFrom (n + 1) xs

/-- Witness that directed edge `u → v` lies on directed context line `ctx[lineIdx] = (A → B)`
with positive orientation: `qSide A B u = 0`, `0 < d`, `n.isPos`, `d • (v - u) = n • (B - A)`. -/
structure EdgeAlign where
  lineIdx : Nat
  d : Int
  n : ZTau
  deriving DecidableEq, Repr

/-- Binary Space Partitioning tree decomposing the pentagon into triangles owned by cells. -/
inductive BspTree where
  | split (a b : QPoint) (left right : BspTree)
  | leaf (cellIdx : Nat)
      (u0 u1 u2 : QPoint)
      (e01 e12 e20 : EdgeAlign)
      (f0 f1 f2 : Nat)
  deriving DecidableEq, Repr

/-- All directed splitting lines appearing in a `BspTree`. -/
def BspTree.splitLines : BspTree → List (QPoint × QPoint)
  | .split a b left right => (a, b) :: (left.splitLines ++ right.splitLines)
  | .leaf .. => []

/-- Check `u ∈ convexHull {p0, p1, p2}` in exact `ℤ[τ]` coordinates. -/
def checkInTriangle (p0 p1 p2 u : QPoint) : Bool :=
  (qSide p0 p1 p2).isPos &&
  (qSide p1 p2 u).isNonneg &&
  (qSide p2 p0 u).isNonneg &&
  (qSide p0 p1 u).isNonneg

/-- Check `u` lies in one of the 3 fan triangles of `qPentagon`. -/
def checkPointInPentagon (u : QPoint) : Bool :=
  checkInTriangle (qPentagon 0) (qPentagon 1) (qPentagon 2) u ||
  checkInTriangle (qPentagon 0) (qPentagon 2) (qPentagon 3) u ||
  checkInTriangle (qPentagon 0) (qPentagon 3) (qPentagon 4) u

/-- Check `u` lies in fan triangle `[cell[0], cell[fanIdx], cell[fanIdx + 1]]`. -/
def checkInCellFan (u : QPoint) (cell : List QPoint) (fanIdx : Nat) : Bool :=
  match nthOpt cell 0, nthOpt cell fanIdx, nthOpt cell (fanIdx + 1) with
  | some p0, some p1, some p2 => checkInTriangle p0 p1 p2 u
  | _, _, _ => false

/-- Check edge alignment witness against `ctx`. -/
def checkEdgeAlign (ctx : List (QPoint × QPoint)) (u v : QPoint) (ea : EdgeAlign) : Bool :=
  match nthOpt ctx ea.lineIdx with
  | some (A, B) =>
    ztauEq (qSide A B u) 0 &&
    intLt 0 ea.d &&
    ea.n.isPos &&
    qpointEq (ea.d • (v - u)) (ea.n • (B - A))
  | none => false

/-- Check that directed line `P → Q` strictly separates the interior of `[u0, u1, u2]` from `otherCell`. -/
def checkSepPair (P Q u0 u1 u2 : QPoint) (otherCell : List QPoint) : Bool :=
  (qSide P Q u0).isNonneg &&
  (qSide P Q u1).isNonneg &&
  (qSide P Q u2).isNonneg &&
  ((qSide P Q u0).isPos || (qSide P Q u1).isPos || (qSide P Q u2).isPos) &&
  otherCell.all (fun w => (qSide Q P w).isNonneg)

def checkLeafSep (u0 u1 u2 : QPoint) (otherCell : List QPoint) : Bool :=
  checkSepPair u0 u1 u0 u1 u2 otherCell ||
  checkSepPair u1 u2 u0 u1 u2 otherCell ||
  checkSepPair u2 u0 u0 u1 u2 otherCell ||
  (cyclicEdges otherCell).any (fun e => checkSepPair e.2 e.1 u0 u1 u2 otherCell)

def dropLeft (a b : QPoint) (cell : List QPoint) : Bool :=
  cell.all (fun w => (qSide b a w).isNonneg)

def dropRight (a b : QPoint) (cell : List QPoint) : Bool :=
  cell.all (fun w => (qSide a b w).isNonneg)

/-- Recursive verifier of the unified coverage + disjointness BSP certificate. -/
def checkBsp (ctx : List (QPoint × QPoint)) (surv : List (Nat × List QPoint)) : BspTree → Bool
  | .split a b left right =>
    (!qpointEq a b) &&
    let lSurv := surv.filter (fun p => !dropLeft a b p.2)
    let rSurv := surv.filter (fun p => !dropRight a b p.2)
    checkBsp ((a, b) :: ctx) lSurv left &&
    checkBsp ((b, a) :: ctx) rSurv right
  | .leaf owner u0 u1 u2 e01 e12 e20 f0 f1 f2 =>
    (qSide u0 u1 u2).isPos &&
    checkEdgeAlign ctx u0 u1 e01 &&
    checkEdgeAlign ctx u1 u2 e12 &&
    checkEdgeAlign ctx u2 u0 e20 &&
    match surv.find? (fun p => Nat.beq p.1 owner) with
    | some (_, ownerCell) =>
      checkInCellFan u0 ownerCell f0 &&
      checkInCellFan u1 ownerCell f1 &&
      checkInCellFan u2 ownerCell f2 &&
      surv.all (fun p => Nat.beq p.1 owner || checkLeafSep u0 u1 u2 p.2)
    | none => false

/-- The 5 counterclockwise boundary edges of `qPentagon`. -/
def initPentagonCtx : List (QPoint × QPoint) :=
  [(qPentagon 0, qPentagon 1),
   (qPentagon 1, qPentagon 2),
   (qPentagon 2, qPentagon 3),
   (qPentagon 3, qPentagon 4),
   (qPentagon 4, qPentagon 0)]

def transformAtom (i : Fin 4) (atom : List QPoint) : List QPoint :=
  orientCell (atom.map (qTransform i))

def allCells (atoms : List (List QPoint)) : List (List QPoint) :=
  (atoms.map (transformAtom 0)) ++
  (atoms.map (transformAtom 1)) ++
  (atoms.map (transformAtom 2)) ++
  (atoms.map (transformAtom 3))

def checkCellValid (poly : List QPoint) : Bool :=
  match poly with
  | p0 :: p1 :: p2 :: _ =>
    (qSide p0 p1 p2).isPos &&
    (cyclicEdges poly).all (fun e =>
      (!qpointEq e.1 e.2) &&
      poly.all (fun c => qpointEq c e.1 || qpointEq c e.2 || (qSide e.1 e.2 c).isPos)) &&
    poly.all checkPointInPentagon
  | _ => false

/-- Top-level computable certificate check for a non-empty 4-part pentagon dissection table. -/
def checkFullDissection (atoms : List (List QPoint)) (tree : BspTree) : Bool :=
  Nat.ble 1 atoms.length &&
  let cells := allCells atoms
  cells.all checkCellValid &&
  checkBsp initPentagonCtx (enumerateFrom 0 cells) tree

end Pentagon
