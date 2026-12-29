import BoxWordPad

/-!
# Rotation of the labels, physical positions and reflected copies
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {A : Fin m → Site (rect a b r r)} {B : Fin m → Site (rect a b t t)}

lemma rotate_Q (w : Mesh 1) (l : ℕ) (p : Label) (x : Site N) (U : Field N) :
    Q w.a (beta 1 w.a) l w.ref (backLabel p) (rotateNode x) (axisMap cyc U) =
      Q w.a (beta 1 w.a) l w.ref p x U := by
  have e : center (beta 1 w.a) l w.ref (backLabel p) = center (beta 1 w.a) l w.ref p :=
    mean_rotate _ _ (0 : Site (Torus.cube w.ref)) p
  rw [Q,Q,Y_rotate,e]

lemma rotate_avg (w : Mesh 1) (l : ℕ) (p : Fin m → Label) (x : Fin m → Site N)
    (T : Finset Vertex) :
    avg w l (backLabel ∘ p) (fun j => rotateNode (x j)) (T.image Board.turn) =
      avg w l p x T := by
  unfold avg
  rw [same_expectation (axis_law cyc) (fun U => density_cycle U (beta 1 w.a) l)
    _ (cont ..)]
  refine congrArg (expectation (beta 1 w.a) (l:ℤ)) (funext fun U => ?_)
  unfold pack
  rw [prod_image turn_inj.injOn]
  exact prod_congr rfl fun v _ => prod_congr rfl fun j _ =>
    rotate_Q w l (p j) (Board.site (x j) v) U

structure Plan (m : ℕ) where
  labels : Fin m → Label
  pos : Fin m → Axis → ℝ

variable {P : Plan m}

def spin (P : Plan m) : Plan m :=
  ⟨backLabel ∘ P.labels, fun j i => P.pos j (cyc i)⟩

lemma spin_three (P : Plan m) : spin (spin (spin P)) = P := by
  have q : ∀ p : Label, backLabel (backLabel (backLabel p)) = p := by decide
  have z : (backLabel ∘ (backLabel ∘ (backLabel ∘ P.labels))) = P.labels :=
    funext fun j => q (P.labels j)
  have y : (fun j i => P.pos j (cyc (cyc (cyc i)))) = P.pos := by
    funext j i; fin_cases i <;> rfl
  simp only [spin,z,y]

def nodes (N : Shape) (w : Mesh 1) (P : Plan m) : Fin m → Site N :=
  fun j i => (Shell.blocks (P.pos j i) w : ℕ)

def dim3 (w : Mesh 1) (a b c : ℕ) := dim (full w c) (full w a) (full w b)

def observation (l : ℕ) (P : Plan m) (a b c : ℕ) (T : Finset Vertex) (w : Mesh 1) :=
  avg w l P.labels (nodes (dim3 w a b c) w P) T

lemma rotate_obs (l : ℕ) (P : Plan m) (a b c : ℕ) (T : Finset Vertex) (w : Mesh 1) :
    observation l (spin P) b c a (T.image Board.turn) w = observation l P a b c T w := by
  have h : dim3 w b c a = (dim3 w a b c) ∘ cyc := by
    funext j;fin_cases j <;> rfl
  unfold observation
  rw [h]
  exact rotate_avg w l P.labels (nodes (dim3 w a b c) w P) T

#print axioms rotate_Q
#print axioms rotate_avg
#print axioms spin_three
#print axioms rotate_obs

end YMCS.Marked.InfiniteBox
