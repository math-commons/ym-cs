import LoopTimeMixedPanel
/-!
# Time-zero Wilson packets on arbitrary clover and Wilson histories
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

namespace Panel

abbrev Seed := Local ⊕ History
abbrev Labelled := List ℕ × Seed

def raw (C : Family) (l : ℕ) (i : Index) : Seed → SiteField i → ℂ :=
  Sum.elim (fun x => x.fn l i) (fun y => read (C i) (stamped C i y))

def between (C : Family) (l : ℕ) (i : Index) (x : Labelled) : SiteField i → ℂ :=
  x.1.foldr (fun j f => attach i (C i j) f) (raw C l i x.2)

def label (j : ℕ) (x : Labelled) : Labelled := (j::x.1,x.2)
def plain (x : Seed) : Labelled := ([],x)
def unmarked (x : Labelled) := plain x.2
def clover (x : Local) := plain (.inl x)
def line (x : History) := plain (.inr x)

def observed (C : Family) (l : ℕ) (i : Index) (x y : Labelled) :=
  site l i (between C l i x) (between C l i y)

lemma between_label (C : Family) (l : ℕ) (i : Index) (x : Labelled) (j : ℕ) :
    between C l i (label j x) = attach i (C i j) (between C l i x) := rfl

lemma between_line (C : Family) (l : ℕ) (i : Index) (x : History) (j : ℕ) :
    between C l i (label j (line x)) = between C l i (line (History.mark j x)) := by
  funext U
  change (insertion (C i j) 0).fn U * read (C i) (stamped C i x) U =
    read (C i) (stamped C i (History.mark j x)) U
  simp only [stamped,History.mark,put,retime_cons,read_cons,Grid.symClock_zero,Int.cast_zero]

lemma between_swap (C : Family) (l : ℕ) (i : Index) (x : Labelled) (j k : ℕ) :
    between C l i (label j (label k x)) = between C l i (label k (label j x)) := by
  funext U
  simp only [between_label,attach]
  exact mul_left_comm _ _ _

lemma label_shift (C : Family) (l : ℕ) (i : Index) (x y : Labelled) (j : ℕ) :
    observed C l i (label j x) y = observed C l i x (label j y) := by
  unfold observed site
  refine congrArg (expectation _ _) (funext fun U => ?_)
  simp only [between_label,attach,mirrored_value,neg_zero,map_mul,insertion_real]
  ring

lemma attach_early {i : Index} {f : SiteField i → ℂ} (h : XJ.Early (split i) f)
    (v : Spatial (Bath.volume i)) : XJ.Early (split i) (attach i v f) := by
  refine ⟨(insertion v 0).cont.mul h.1,fun U => ?_⟩
  rw [attach,h.2]
  have q := closed_fill (split i) (show (0:ℤ) ≤ 0 from le_rfl)
    (by simpa only [zero_add,Int.natCast_pos] using (Bath.volume i 2).pos) U
  rw [Int.cast_zero] at q
  exact congrArg (fun w => v.eval w * f U) q

variable (e : (u : Filter Index) ≤ tower) (a : Law l μ u C Q₀ S)
include e a

lemma raw_early (x : Seed) :
    ∀ᶠ i in (u : Filter Index), XJ.Early (split i) (raw C l i x) := by
  cases x with
  | inl p => exact (p.early l).filter_mono e
  | inr p =>
    filter_upwards [a.timed.grows.front p.forward] with i h
    exact ⟨read_cont ..,read_fill _ _ h⟩

lemma early (x : Labelled) :
    ∀ᶠ i in (u : Filter Index), XJ.Early (split i) (between C l i x) := by
  obtain ⟨d,z⟩ := x
  induction d with
  | nil => exact raw_early e a z
  | cons j d h =>
    filter_upwards [h] with i p
    exact attach_early p (C i j)

end Panel
end Mixed

#print axioms Mixed.Panel.between_label
#print axioms Mixed.Panel.between_line
#print axioms Mixed.Panel.between_swap
#print axioms Mixed.Panel.label_shift
#print axioms Mixed.Panel.attach_early
#print axioms Mixed.Panel.raw_early
#print axioms Mixed.Panel.early

end YMCS.Torus.WilsonLoop.Time
