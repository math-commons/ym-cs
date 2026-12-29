import LoopTimeMixedPlane
/-!
# One positive family containing clover words and delayed Wilson histories
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Mixed
open Bath
open InfiniteBox (StateWord Plan Coordinates entry lattice doubled)
open ThermalBound (Scalar)
variable {C : Family} {l : ℕ} {μ : ℝ} {u : Ultrafilter Index} {Q₀ : ProbabilityMeasure TraceBox}

abbrev Test := Local ⊕ Wire

def push (t : ℝ≥0) : Test → Test := Sum.map (Local.later t) (fun y => y.later t)

def eval (C : Family) (l : ℕ) (i : Index) : Test → SiteField i → ℂ :=
  Sum.elim (fun x => x.fn l i) (fun y => y.fn C i)

def matrix (C : Family) (l : ℕ) (i : Index) (x y : Test) :=
  finite l i (eval C l i x) (eval C l i y)

lemma eval_cont (C : Family) (l : ℕ) (i : Index) (x : Test) : Continuous (eval C l i x) := by
  cases x with
  | inl p => exact p.cont l i
  | inr p => exact read_cont _ _

lemma eval_shift (C : Family) (l : ℕ) (i : Index) (x : Test) (t : ℝ≥0) :
    eval C l i (push t x) = translate t i (eval C l i x) := by
  cases x with
  | inl p => exact p.later_fn l t i
  | inr p => exact p.later_fn t C i

lemma matrix_shift (C : Family) (l : ℕ) (i : Index) (x y : Test) (t : ℝ≥0) :
    matrix C l i (push t x) y = matrix C l i x (push t y) := by
  rw [matrix,matrix,eval_shift,eval_shift]
  exact plane_symmetry _ _ (eval_cont _ _ _ _) (eval_cont _ _ _ _) _

variable (e : (u : Filter Index) ≤ tower) (a : Law l μ u C Q₀ S)
include e a

lemma eval_early (x : Test) :
    ∀ᶠ i in (u : Filter Index), XJ.Early (split i) (eval C l i x) := by
  cases x with
  | inl p => exact (p.early l).filter_mono e
  | inr p => exact p.early e a.timed.grows

def normEntry (l : ℕ) (S : Grid.Data) : Test → ℂ :=
  Sum.elim (fun x => InfiniteBox.kernel l x.source x.source)
    (fun y => overlap S y.story y.story)

lemma diagonal (x : Test) :
    Tendsto (fun i => matrix C l i x x) u (𝓝 (normEntry l S x)) := by
  cases x with
  | inl p => exact Local.converge a.clovers p p
  | inr p => exact Wire.converge p p e a

lemma norm_limit (x : Test) :
    Tendsto (fun i => XJ.normRP (beta 1 i.2.a) l (eval C l i x)) u
      (𝓝 (Real.sqrt (normEntry l S x).re)) :=
  ((Complex.continuous_re.tendsto _).comp (diagonal e a x)).sqrt

theorem matrix_limit (x y : Test) :
    ∃ z, Tendsto (fun i => matrix C l i x y) u (𝓝 z) := by
  have h := (norm_limit e a y).mul (norm_limit e a x)
  refine bounded_limit (U:=u) (B:=Real.sqrt (normEntry l S y).re * Real.sqrt (normEntry l S x).re+1) ?_
  filter_upwards [eval_early e a x,eval_early e a y,h.eventually_lt_const (lt_add_one _)]
    with i p q b
  exact (XJ.rp_schwarz (InfiniteBox.held _) l q p).trans b.le

end Mixed

#print axioms Mixed.eval_cont
#print axioms Mixed.eval_shift
#print axioms Mixed.matrix_shift
#print axioms Mixed.eval_early
#print axioms Mixed.diagonal
#print axioms Mixed.norm_limit
#print axioms Mixed.matrix_limit

end YMCS.Torus.WilsonLoop.Time
