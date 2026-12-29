import CrossTraceRatio
import CrossingPlateau

/-!
# Expanding the common signed estimate on complex sums of words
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
variable {e : v = r+1+s} {o : t = n+1+r} {q : u = t+1+v}
variable {W Z : Fin m → StateWord} {M : Grid m}

open Shell.LocalPhase

def total {α : Type} (z : ι → ℂ) (f : ι → α → ℂ) (x : α) := ∑ i, z i * f i x

def contract (z y : ι → ℂ) (B : ι → ι → ℂ) :=
  ∑ i, ∑ j, z i * conj (y j) * B i j

lemma total_inner (β : ℝ) (l : ℕ) {F G : ι → Field N → ℂ}
    (a : ∀ i, Continuous (F i)) (b : ∀ i, Continuous (G i)) (z y : ι → ℂ) :
    innerRP β l (total z F) (total y G) = contract z y (fun i j => innerRP β l (F i) (G j)) := by
  let B (i j : ι) (U : Field N) := z i * conj (y j) * (F i U * conj (G j (reflectField U)))
  have h (i j) : Continuous (B i j) :=
    continuous_const.mul ((a i).mul (Complex.continuous_conj.comp ((b j).comp XJ.reflect_cont)))
  have s (i j) : z i * conj (y j) * innerRP β l (F i) (G j) =
      expectation β l (B i j) := (expect_factor ..).symm
  have row (i : ι) := sum_mean β l (B i) (h i)
  simp only [contract,s,row]
  rw [sum_mean β l _ (fun i => continuous_finsetSum _ (fun j _ => h i j))]
  refine congrArg (expectation β (l:ℤ)) (funext fun U => ?_)
  simp only [total,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold B
  ring

def start (U : Field (rect a b r r)) : Port a b r :=
  early (N:=rect a b r r) (count a b r r) U

lemma combine {f g : Probe a b r} {F G : ι → Field (rect a b r r) → ℂ}
    {z y : ι → ℂ} (β : ℝ) (l : ℕ)
    (h : ∀ U, f (start U) = total z F U) (k : ∀ U, g (start U) = total y G U)
    (p : ∀ i, Continuous (F i)) (q : ∀ i, Continuous (G i)) :
    prob β l f g = contract z y (fun i j => innerRP β l (F i) (G j)) :=
  (CrossTrace.identify β l h k).trans (total_inner _ _ p q _ _)

#print axioms total_inner
#print axioms combine

end YMCS.Marked.InfiniteBox.FourStrip
