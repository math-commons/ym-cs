import LoopTimeCorridorDouble
/-!
# A uniform mixed estimate from the two perpendicular time cuts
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

namespace Corridor
variable {i : Index} {f g : Obs i} {d k m h q : ℤ}

variable {M : ℝ}

def WireRead (f : Obs i) : Prop :=
  ∃ (D : ℕ → Spatial (Bath.volume i)) (w : Tape ℤ), f = read D w

lemma WireRead.cont (w : WireRead f) : Continuous f := by
  obtain ⟨D,t,rfl⟩ := w
  exact read_cont _ _

lemma WireRead.shift (w : WireRead f) (d : ℤ) : WireRead (tr d f) := by
  obtain ⟨D,t,rfl⟩ := w
  exact ⟨D,move d t,funext fun U => (read_move D d t U).symm⟩

lemma read_double (D : ℕ → Spatial (Bath.volume i)) (w : Tape ℤ) :
    twin (i:=i) (read D w) = read D (reverse w ++ w) := by
  funext U
  simp only [twin,Pi.mul_apply,flip,read_reverse,read_real,read_append]

lemma WireRead.doubled (w : WireRead f) : WireRead (twin f) := by
  obtain ⟨D,t,rfl⟩ := w
  exact ⟨D,_,read_double _ _⟩

lemma WireRead.short (w : WireRead f) (l : ℕ) : sq l f ≤ 1 := by
  obtain ⟨D,t,d⟩ := w.doubled
  rw [sq,d]
  exact (Complex.re_le_norm _).trans (moment_le _ _ D (cube_even i.2 i.1) t)

theorem split_pair (a : Hot i) (cf : Continuous f) (w : WireRead g)
    (y : Safe (tr (-q) (twin f))) (z : Safe (tr q (twin g)))
    (b : 1 ≤ M) (r : sq l (tr (-q) (twin f)) ≤ M) :
    sq l (g*f) ≤ M := by
  have x := bound_pair l a z y
  rw [shift_mean _ _ _ (twin_cont w.cont) (twin_cont cf),flip_twin,
    add_neg_cancel,tr_zero,← twin_mul] at x
  unfold sq
  linarith only [x,b,r,(w.doubled.shift q).short l]

theorem split_bound (a : Hot i) (cf : Continuous f) (w : WireRead g)
    (y : Safe (tr (-q) (twin f))) (z : Safe (tr q (twin g)))
    (u : 1 ≤ M)
    (b : Small l (tr (-q) f) m M) (r : Small l (tr (q-length i) f) m M)
    (p : m ≤ q) (s : q ≤ length i - m) :
    sq l (g*f) ≤ M :=
  split_pair a cf w y z u (opposite_estimate a cf b r p s)

end Corridor
end Mixed

#print axioms Mixed.Corridor.WireRead.cont
#print axioms Mixed.Corridor.WireRead.shift
#print axioms Mixed.Corridor.read_double
#print axioms Mixed.Corridor.WireRead.doubled
#print axioms Mixed.Corridor.WireRead.short
#print axioms Mixed.Corridor.split_pair
#print axioms Mixed.Corridor.split_bound

end YMCS.Torus.WilsonLoop.Time
