import LoopTimeMixedEarlier
/-!
# The clover sector pairs with only the projected part of a time-zero Wilson history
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

open Transfer
variable {K : Combined l u C S} {ψ : Test → E}
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {A : Model S F} {B : CommonTime.Flow G} {χ : StateWord → G}


def stamped (C : Family) (i : Index) (x : History) : Tape ℤ :=
  retime ((experiment C).symClock i) x.word

def staged (C : Family) (i : Index) (x : History) (z : ℤ) : SiteField i → ℂ :=
  read (C i) (move z (stamped C i x))

def NegligibleOffset (z : Mesh 1 → ℤ) :=
  Tendsto (fun w => w.a * (z w:ℝ)) BoxControl.fine (𝓝 0)

variable {z : Mesh 1 → ℤ}

lemma NegligibleOffset.const (j : ℤ) : NegligibleOffset (fun _ => j) := by
  simpa only [NegligibleOffset,zero_mul] using BoxControl.shrinks.mul_const (j:ℝ)

def NegligibleOffset.delay (e : NegligibleOffset z) (x : History) (s : ℝ≥0) (p : 0 < s) : Wire :=
  ⟨x,s,p,fun w => z w + ticks s w,by
    simpa only [Int.cast_add,mul_add,zero_add,ticks] using
      (show Tendsto (fun w => w.a * (z w:ℝ)) BoxControl.fine (𝓝 0) from e).add (InfiniteBox.round_limit (s:ℝ))⟩

lemma NegligibleOffset.delay_fn (e : NegligibleOffset z) (C : Family) (i : Index)
    (x : History) (s : ℝ≥0) (p : 0 < s) :
    (e.delay x s p).fn C i = translate s i (staged C i x (z i.2)) := by
  funext U
  simp only [Wire.fn,Wire.film,staged,stamped,delay,translate,← read_move,move_move]

lemma NegligibleOffset.delay_state [CompleteSpace E] (e : NegligibleOffset z) (A : Model S E)
    (x : History) (s : ℝ≥0) (p : 0 < s) :
    (e.delay x s p).realize A = (reduced A.flow).T s (project A.flow (A.state x)) := by
  apply Subtype.ext
  rw [reduced_apply,propagate_project A.flow p,A.shift]
  rfl

namespace Motion
variable (a : Motion K ψ A B χ)
include a

lemma measured (x y : Test) :
    Tendsto (fun i => matrix C l i x y) u (𝓝 ⟪ψ x,ψ y⟫_ℂ) := by
  rw [a.joint.inner]
  exact K.limit _ _

theorem boundary (v : Local) (x : History) (e : NegligibleOffset z) :
    Tendsto (fun i => finite l i (v.fn l i) (staged C i x (z i.2))) u
      (𝓝 ⟪a.J (χ v.source),a.I (project A.flow (A.state x))⟫_ℂ) := by
  obtain ⟨y,s,p,rfl⟩ := v.predecessor
  have f (i) : finite l i ((y.later s).fn l i) (staged C i x (z i.2)) =
      matrix C l i (.inl y) (.inr (e.delay x s p)) := by
    change _ = finite l i (y.fn l i) ((e.delay x s p).fn C i)
    rw [Local.later_fn,e.delay_fn]
    exact plane_symmetry _ _ (y.cont _ _) (read_cont _ _) _
  simp only [f]
  have g := a.measured (.inl y) (.inr (e.delay x s p))
  rw [← a.locals,← a.wires,e.delay_state,← a.wires_shift,← a.D.symm,a.local_shift,
    a.clovers.shifts.2] at g
  exact g

end Motion

end Mixed

#print axioms Mixed.NegligibleOffset.const
#print axioms Mixed.NegligibleOffset.delay
#print axioms Mixed.NegligibleOffset.delay_fn
#print axioms Mixed.NegligibleOffset.delay_state
#print axioms Mixed.Motion.measured
#print axioms Mixed.Motion.boundary

end YMCS.Torus.WilsonLoop.Time
