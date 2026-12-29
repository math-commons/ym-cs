import QuantizedLengths

/-!
# The outer strips converge to front and reversed inner products
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Quantized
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

open FourStrip
open Quantize (Pairs Table)
variable {o : Fin m}

def nearEnd (l n : ℕ) (W : Fin m → StateWord) :=
  family l W (periods (large n) (large n) (twice n)) 0 0

def farEnd (l c n : ℕ) (W : Fin m → StateWord) :=
  family l W (periods (large n) (large n) (third n)) ((slide c n:ℝ)/3) ((slide c n:ℝ)/3)

lemma geometry (h : c ≤ n) : third n = low (third c) (n-c) := by
  unfold low third
  omega

lemma period (h : c ≤ n) :
    periods (large n) (large n) (third n) 2 = 2*((slide c n:ℝ)/3 + (third c:ℝ)/3) := by
  simp [periods,geometry h,low,slide,BoxControl.length]
  ring

lemma safe (h : ∀ i, Short (third c) (W i)) :
    ∀ᶠ n in atTop, FourStrip.Safe (large n) (twice n) (slide c n) (third n) W := by
  have b (i j) := (longBox.clear (pair_inj (W i).upper (W j).upper)).and
    (shortBox.clear (past (h i) (h j)))
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (b i),eventually_ge_atTop c] with n y k
  refine ⟨fun i j => ?_,fun i j => (turn 0 (period k) (y i j).2).1⟩
  simpa only [move_zero] using (y i j).1

lemma near_limit (p : Scalar l r) (W : Fin m → StateWord) :
    CrossTrace.Tracks atTop (fun n => nearEnd l n W) (FourStrip.front l W) := by
  intro i j
  simp only [nearEnd,family,move_zero]
  exact (limit p (pair_inj (W i).upper (W j).upper) longBox.comparable).const_mul _

lemma far_limit (p : Scalar l r) (h : ∀ i, Short (third c) (W i)) :
    CrossTrace.Tracks atTop (fun n => farEnd l c n W) (back l (third c) W) := by
  intro i j
  refine ((limit p (past (h i) (h j)) shortBox.comparable).const_mul
    (sign (W j).data)).congr' ?_
  filter_upwards [shortBox.clear (past (h i) (h j)),eventually_ge_atTop c] with n y k
  exact congrArg (sign (W j).data * ·) (turn l (period k) y).2.symm

#print axioms geometry
#print axioms period
#print axioms safe
#print axioms near_limit
#print axioms far_limit

end YMCS.Marked.InfiniteBox.Quantized
