import SlabPadReflection

/-!
# Transfer a whole reflected half with its change of mean
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.Padding
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
variable {N : Shape} {o : Mesh 1} {k : ℤ} {a b j r s l n m t : ℕ} {u β H K : ℝ}
    {i : Axis} {T R : Finset Vertex}
variable {x : Site N} {z : ℂ}
open XJ.Match.Cross.Gram
variable {X : Site (rect a b r r)} {Y : Site (rect a b t t)}

def drift (u β : ℝ) (l : ℕ) (i : Axis) (a b r t : ℕ) :=
  LengthChange.change u β l (diag i) (rect a b r r) (rect a b t t)

lemma drift_real (u β : ℝ) (l : ℕ) (i : Axis) (a b r t : ℕ) :
    conj (drift u β l i a b r t) = drift u β l i a b r t := by
  simp only [drift,LengthChange.change,map_div₀,map_sub,map_pow,Complex.conj_ofReal,
    ← Complex.star_def,target_real]

def portion (u β : ℝ) (l : ℕ) (i : Axis) (X : Site (rect a b r r))
    (z : ℂ) (T : Finset Vertex) (V : Port a b r) :=
  word u β l i X z T (LinkRP.fill (N:=rect a b r r) V)

lemma shift_point {M : Shape} (x : Site N) (y : Site M) (U : Field N) (V : Field M)
    (u : ℝ) (l : ℕ) (p : Label) (h : Torus.Y β U x p = Torus.Y β V y p) (z : ℂ) :
    localQ u β l p x U + z = localQ u β l p y V + (z + LengthChange.change u β l p N M) := by
  rw [localQ,localQ,h,LengthChange.change,target_const _ _ _ x 0,target_const _ _ _ y 0]
  ring

lemma on_long (e : t = r+1+s) (h : Together X Y) (g : margin r 2 X) (f : Front T)
    (u β : ℝ) (l : ℕ) (i : Axis) (z : ℂ) (U : Field (rect a b t t)) :
    (portion u β l i X z T ∘ Strip.left e)
      (early (N:=rect a b t t) (LengthChange.count a b t t) U) =
      word u β l i Y (z + drift u β l i a b r t) T U := by
  refine prod_congr rfl fun v q => ?_
  have m := matched e (together_site h (f v q)) (front_margin g (f v q)) U β (diag i)
  exact shift_point _ _ _ _ u l _ m z

theorem move_square (v : 0 ≤ β) (e : t = r+1+s) (h : Together X Y)
    (g : margin r 2 X) (f : Front T) (u : ℝ) (l : ℕ) (i : Axis)
    (q : conj z = z) :
    let G := word u β l i Y (z + drift u β l i a b r t) T
    (innerRP β l G G).re ≤ factor β l a b r s t * (value u β l i X z (Board.join T T)).re := by
  have m := square_pad v l a b e (portion u β l i X z T)
    ((word_cont ..).comp fill_cont)
  have j := word_early (LengthChange.count a b r r) g f u β l i z
  dsimp only
  rw [← reflect_word _ _ _ _ _ q f f]
  exact le_trans (square_identify β l _ _ _ (on_long e h g f u β l i z)).symm.le
    (m.trans_eq (congrArg (factor β l a b r s t * ·) (square_identify β l _ _ _ j.2)))

#print axioms drift_real
#print axioms shift_point
#print axioms on_long
#print axioms move_square

end YMCS.Marked.Padding
