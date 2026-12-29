import DriftCharge
/-!
# The signed Wilson polynomial on a finite lattice
Spatial and temporal periods need not form a rectangular box. The
unmarked integral is independent of the chosen flat central seams.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Lattice
open Matrix MeasureTheory Torus.Vacuum.Forest.Coupling Torus.Bridge
open scoped ComplexConjugate
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

abbrev Steps (S : Type) := S → Axis → S
abbrev Links (S : Type) := S × Axis → SU
abbrev State (S : Type) := S × Color × Torus.Spin
abbrev Signs (S : Type) := S → Axis → ℂ
abbrev law (S : Type) [Fintype S] := Measure.pi (fun _ : S × Axis => haar)

def face (d : Steps S) (U : Links S) (x : S) (i j : Axis) : SU :=
  U (x,i) * U (d x i,j) * (U (d x j,i))⁻¹ * (U (x,j))⁻¹

def gauge (d : Steps S) (β : ℝ) (n : ℕ) (U : Links S) :=
  ∏ x, ∏ i : Axis, plaquette β n (face d U x (i+1) (i+2))

def shift (d : Steps S) (z : Signs S) (U : Links S) (i : Axis)
    (x y : S) (c b : Color) : ℂ :=
  if d x i = y then z x i * (U (x,i)).val c b else 0

def hop (d : Steps S) (z : Signs S) (U : Links S) (i : Axis)
    (a b : State S) : ℂ :=
  ((1 - gamma i) a.2.2 b.2.2 / 2) * shift d z U i a.1 b.1 a.2.1 b.2.1 +
  ((1 + gamma i) a.2.2 b.2.2 / 2) * star (shift d z U i b.1 a.1 b.2.1 a.2.1)

def dirac (d : Steps S) (z : Signs S) (U : Links S) : Matrix (State S) (State S) ℂ :=
  Matrix.of fun a b =>
    (if a = b then 2 else 0) - ∑ i : Axis, hop d z U i a b

def weight (d : Steps S) (z : Signs S) (β : ℝ) (j r : ℕ) (U : Links S) : ℂ :=
  (gauge d β j U:ℂ) * (dirac d z U).det ^ r

def reading (d : Steps S) (z : Signs S) (β : ℝ) (j r : ℕ) :=
  ∫ U, weight d z β j r U ∂law S

def partition (d : Steps S) (β : ℝ) (j r : ℕ) := reading d 1 β j r

lemma original (N : Shape) (β : ℝ) (j r : ℕ) :
    (reading (S:=Site N) Torus.step Torus.seam β j r).re =
    Chart.signedSum β r j N := rfl

omit [Fintype S] in
lemma dirac_cont (d : Steps S) (z : Signs S) : Continuous (dirac d z) := by
  have e (i : Axis) (x y : S) (c b : Color) :
      Continuous (fun U => shift d z U i x y c b) := by
    unfold shift
    split
    · exact continuous_const.mul ((continuous_apply _).subtype_val.matrix_elem _ _)
    exact continuous_const
  apply continuous_matrix
  intro a b
  apply Continuous.sub continuous_const
  apply continuous_finsetSum
  intro i _
  exact (continuous_const.mul (e _ _ _ _ _)).add (continuous_const.mul (e _ _ _ _ _).star)

lemma weight_cont (d : Steps S) (z : Signs S) (β : ℝ) (j r : ℕ) :
    Continuous (weight d z β j r) := by
  have h : Continuous (gauge d β j) := by
    apply continuous_finsetProd
    intro x _
    apply continuous_finsetProd
    intro i _
    have p : Continuous (fun U => face d U x (i+1) (i+2)) := by unfold face; fun_prop
    have q := Complex.continuous_re.comp p.subtype_val.matrix_trace
    exact continuous_const.mul ((continuous_const.add ((continuous_const.mul
      (continuous_const.add (q.div_const _))).div_const _)).pow j)
  exact (Complex.continuous_ofReal.comp h).mul ((dirac_cont d z).matrix_det.pow _)

lemma weight_int (d : Steps S) (z : Signs S) (β : ℝ) (j r : ℕ) :
    Integrable (weight d z β j r) (law S) :=
  (weight_cont d z β j r).integrable_of_hasCompactSupport (.of_compactSpace _)

end Lattice

#print axioms Lattice.original
#print axioms Lattice.dirac_cont
#print axioms Lattice.weight_cont
#print axioms Lattice.weight_int

end FiveBox
end YMCS.Marked.FiniteLevel
