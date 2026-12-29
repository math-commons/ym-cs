import FourStripPrice

/-!
# Convergence of both end matrices by a half-turn
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.FourStrip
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
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {sites : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open Space
open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {ι : Type} [Fintype ι] {x y : StateWord}

open CrossTrace (Grid Tests Probe Cross earlyPart latePart duo prob)
variable {u v w₀ : ℕ} {β : ℝ}
variable {W Z : Fin m → StateWord} {M : Grid m}

def front (l : ℕ) (W : Fin m → StateWord) : Grid m := fun i j => kernel l (W i) (W j)

def back (l c : ℕ) (W : Fin m → StateWord) : Grid m :=
  fun i j => InfiniteBox.gram l (move (W i).data (-((c:ℝ)/3))) (move (W j).data (-((c:ℝ)/3)))

def first (l c n : ℕ) (W : Fin m → StateWord) :=
  family l W (periods (large n) (large n) (high c n)) 0 0

def last (l c n : ℕ) (W : Fin m → StateWord) :=
  family l W (periods (large n) (large n) (low c n)) ((↑(3*n:ℕ):ℝ)/3) ((↑(3*n:ℕ):ℝ)/3)

lemma low_period (n c : ℕ) :
    periods (large n) (large n) (low c n) 2 = 2*((↑(3*n:ℕ):ℝ)/3 + (c:ℝ)/3) := by
  simp [periods,low,BoxControl.length]
  ring

lemma safe (h : ∀ i, Short c (W i)) :
    ∀ᶠ n in atTop, Safe (large n) (high c n) (3*n) (low c n) W := by
  have b (i j) := ((usable_high c).clear (pair_inj (W i).upper (W j).upper)).and
    ((usable_low c).clear (past (h i) (h j)))
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (b i)] with n y
  refine ⟨fun i j => ?_,fun i j => (turn 0 (low_period n c) (y i j).2).1⟩
  simpa only [move_zero] using (y i j).1

lemma first_limit (p : Scalar l r) (c : ℕ) (W : Fin m → StateWord) :
    CrossTrace.Tracks atTop (fun n => first l c n W) (front l W) := by
  intro i j
  simp only [first,family,move_zero]
  exact (limit p (pair_inj (W i).upper (W j).upper) (usable_high c).comparable).const_mul _

lemma last_limit (p : Scalar l r) (h : ∀ i, Short c (W i)) :
    CrossTrace.Tracks atTop (fun n => last l c n W) (back l c W) := by
  intro i j
  refine ((limit p (past (h i) (h j)) (usable_low c).comparable).const_mul
    (sign (W j).data)).congr' ?_
  filter_upwards [(usable_low c).clear (past (h i) (h j))] with n y
  exact congrArg (sign (W j).data * ·) (turn l (low_period n c) y).2.symm

#print axioms low_period
#print axioms safe
#print axioms first_limit
#print axioms last_limit

end YMCS.Marked.InfiniteBox.FourStrip
