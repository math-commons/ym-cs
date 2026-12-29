import SingularLayer
/-!
# A finite Wilson slice on two spatial permutations
The spatial signs are periodic. Put the single negative spin seam
on the closing time direction, independent of spatial geometry.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Board
open Matrix MeasureTheory WilsonSlice Torus.Vacuum.Forest.Coupling Torus.Bridge
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {S J : Type} [Fintype S] [DecidableEq S] [Fintype J]

abbrev Steps (S : Type) := Fin 2 → Equiv.Perm S
abbrev Row (S : Type) := Color × S
abbrev Edge (S : Type) := S × Fin 2
abbrev Links (S : Type) := Edge S → SU
abbrev Line (S : Type) := S → SU
abbrev sides (S : Type) [Fintype S] := Measure.pi (fun _ : Edge S => haar)
abbrev upright (S : Type) [Fintype S] := Measure.pi (fun _ : S => haar)

variable (d : Steps S)

def src (e : Edge S) := e.1
def dst (e : Edge S) := d e.2 e.1

def hop (X : Links S) (i : Fin 2) : Mat (Row S) :=
  move (d i) (fun _ => 1) (fun x => X (x,i))

lemma hop_unitary (X : Links S) (i : Fin 2) : (hop d X i)ᴴ * hop d X i = 1 :=
  move_unitary _ _ _ (d i).injective (by simp)

omit [Fintype S] in
lemma hop_cont (i : Fin 2) : Continuous (fun X => hop d X i) :=
  (move_continuous (d i) (fun _ => 1)).comp (continuous_pi fun x => continuous_apply (x,i))

def pivot (X : Links S) := Torus.Bridge.center (hop d X 0) (hop d X 1)
def coupling (X : Links S) := corner (hop d X 0) (hop d X 1)
def slice (X : Links S) := layer (pivot d X) (coupling d X)

lemma pivot_pos (X : Links S) : (pivot d X).PosSemidef :=
  LatticeTrace.positive _ _ _ (hop_unitary d X 0) (hop_unitary d X 1) le_rfl

lemma slice_pos (X : Links S) : (slice d X).PosSemidef :=
  layer_positive _ (pivot_pos d X)

lemma slice_cont : Continuous (slice d) := spatial_layer (hop_cont d 0) (hop_cont d 1)

def pla (X : Links S) (x : S) :=
  X (x,0) * X (d 0 x,1) * (X (d 1 x,0))⁻¹ * (X (x,1))⁻¹

def area (β : ℝ) (j : ℕ) (X : Links S) :=
  ∏ x, plaquette β j (pla d X x)

def tile (β : ℝ) (j : ℕ) (Y X : Links S) (v : Line S) : ℂ :=
  bond β j Y (rotate src (dst d) v⁻¹ X)

omit [DecidableEq S] in
lemma area_pos {β : ℝ} (p : 0 ≤ β) (j : ℕ) (X : Links S) : 0 < area d β j X :=
  prod_pos fun _ _ => plaquette_pos p _ _

omit [DecidableEq S] in
lemma area_cont (β : ℝ) (j : ℕ) : Continuous (area d β j) := by
  apply continuous_finsetProd
  intro x _
  have q : Continuous (fun X : Links S => pla d X x) := by unfold pla; fun_prop
  have h := Complex.continuous_re.comp q.subtype_val.matrix_trace
  exact continuous_const.mul ((continuous_const.add ((continuous_const.mul
    (continuous_const.add (h.div_const _))).div_const _)).pow j)

end Board

#print axioms Board.hop_unitary
#print axioms Board.hop_cont
#print axioms Board.pivot_pos
#print axioms Board.slice_pos
#print axioms Board.slice_cont
#print axioms Board.area_pos
#print axioms Board.area_cont

end FiveBox
end YMCS.Marked.FiniteLevel
