import Solution.BabyJubJubScalarMulGF2.SchoolMul

/-! The scalar multiplication is written once against `ScalarOps`. The builder runs it on
gate wires, the proofs run it on field elements, and the measurement test runs it on
bit-sliced machine words. -/

namespace Solution.BabyJubJubScalarMulGF2.Binary

structure ScalarOps (m : Type → Type) (Bit S : Type) where
  literal : Nat → S
  add : S → S → m S
  sub : S → S → m S
  mul : S → S → m S
  mulConst : Nat → S → m S
  double : S → m S
  /-- `select b x y` is `x` when `b` is set. -/
  select : Bit → S → S → m S

/-- The loop state `(X : Y : Z)`. -/
structure Proj (S : Type) where
  X : S
  Y : S
  Z : S

/-- Extended coordinates `(X : Y : Z : T)`. -/
structure ExtPt (S : Type) where
  X : S
  Y : S
  Z : S
  T : S

/-- Products by the base point `(x, y)`: by `x`, `y`, `x + y` and `d·x·y`, each precomputed once. -/
structure BaseOps (m : Type → Type) (S : Type) where
  mulX : S → m S
  mulY : S → m S
  mulSum : S → m S
  mulDT : S → m S

abbrev Fq := Specs.BabyJubJub.Fq

abbrev coeffA : Nat := 168700
abbrev coeffD : Nat := 168696

variable {m : Type → Type} {Bit S : Type} [Monad m] (ops : ScalarOps m Bit S)

/-- `dbl-2008-hwcd`. It never reads `T`, so the loop state does not carry it. -/
def dbl (P : Proj S) : m (ExtPt S) := do
  let xx ← ops.mul P.X P.X
  let yy ← ops.mul P.Y P.Y
  let zz ← ops.mul P.Z P.Z
  let c ← ops.double zz
  let ax ← ops.mulConst coeffA xx
  let s ← ops.add P.X P.Y
  let ss ← ops.mul s s
  let e₁ ← ops.sub ss xx
  let e ← ops.sub e₁ yy
  let g ← ops.add ax yy
  let f ← ops.sub g c
  let h ← ops.sub ax yy
  let x ← ops.mul e f
  let y ← ops.mul g h
  let z ← ops.mul f g
  let t ← ops.mul e h
  return ⟨x, y, z, t⟩

/-- Unified `add-2008-hwcd` with the base point's `Z = 1`. It skips `T₃` because the next
doubling does not read it. -/
def madd (base : BaseOps m S) (P : ExtPt S) : m (Proj S) := do
  let a ← base.mulX P.X
  let b ← base.mulY P.Y
  let c ← base.mulDT P.T
  let s ← ops.add P.X P.Y
  let e₀ ← base.mulSum s
  let e₁ ← ops.sub e₀ a
  let e ← ops.sub e₁ b
  let f ← ops.sub P.Z c
  let g ← ops.add P.Z c
  let aa ← ops.mulConst coeffA a
  let h ← ops.sub b aa
  let x ← ops.mul e f
  let y ← ops.mul g h
  let z ← ops.mul f g
  return ⟨x, y, z⟩

/-- One bit of the spec's double-and-add. Both candidates are computed and one is kept. -/
def ladderStep (base : BaseOps m S) (bit : Bit) (acc : Proj S) : m (Proj S) := do
  let d ← dbl ops acc
  let s ← madd ops base d
  let x ← ops.select bit s.X d.X
  let y ← ops.select bit s.Y d.Y
  let z ← ops.select bit s.Z d.Z
  return ⟨x, y, z⟩

/-- Consume the listed scalar bits in order. -/
def ladder (base : BaseOps m S) (bits : Nat → Bit) : List Nat → Proj S → m (Proj S)
  | [], acc => pure acc
  | i :: is, acc => do ladder base bits is (← ladderStep ops base (bits i) acc)

/-- Left-to-right square-and-multiply: every listed bit squares, a set bit also multiplies
by `z`. -/
def powChain (z : S) : List Bool → S → m S
  | [], acc => pure acc
  | false :: bs, acc => do powChain z bs (← ops.mul acc acc)
  | true :: bs, acc => do
    let sq ← ops.mul acc acc
    powChain z bs (← ops.mul sq z)

/-- The bits of `q - 2` below its leading one, most significant first. -/
def invBits : List Bool := (List.range 253).reverse.map (modulus - 2).testBit

/-- Divide by `Z` through `Z^e`, where the chain `bs` encodes `e = q - 2`. -/
def affine (bs : List Bool) (P : Proj S) : m (S × S) := do
  let zinv ← powChain ops P.Z bs P.Z
  let x ← ops.mul P.X zinv
  let y ← ops.mul P.Y zinv
  return (x, y)

/-- Double-and-add over the bit indices `is`, then return to affine coordinates through the
chain `bs`. The lists are parameters so that proofs never unfold a concrete one. -/
def scalarMulWith (is : List Nat) (bs : List Bool) (base : BaseOps m S) (bits : Nat → Bit) :
    m (S × S) := do
  let acc ← ladder ops base bits is ⟨ops.literal 0, ops.literal 1, ops.literal 1⟩
  affine ops bs acc

def varBase (x y sum dxy : S) : BaseOps m S where
  mulX a := ops.mul a x
  mulY a := ops.mul a y
  mulSum a := ops.mul a sum
  mulDT a := ops.mul a dxy

def scalarMulVar (is : List Nat) (bs : List Bool) (bits : Nat → Bit) (x y : S) :
    m (S × S) := do
  let xy ← ops.mul x y
  let dxy ← ops.mulConst coeffD xy
  let sum ← ops.add x y
  scalarMulWith ops is bs (varBase ops x y sum dxy) bits

def wordOps {W : Type} (g : Gates m W) : ScalarOps m W (Word W) where
  literal k := literal g (k % modulus)
  add := modAdd g
  sub := modSub g
  mul := mulSchool g
  mulConst := windowMulConst g
  double := double g
  select := select g

/-- The variable-base circuit on a little-endian scalar and a canonical point, from bit 253
down to bit 0 as in `Specs.BabyJubJub.mul`. -/
def scalarMul {W : Type} (g : Gates m W) (k x y : Word W) : m (Word W × Word W) :=
  scalarMulVar (wordOps g) (List.range 254).reverse invBits (wireAt g k) x y

end Solution.BabyJubJubScalarMulGF2.Binary
