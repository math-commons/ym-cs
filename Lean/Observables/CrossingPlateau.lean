import CrossingDiagonal
import HorizonLimit

/-!
# Convergence to the full stationary pairing for two independently moving words
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Crossing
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

variable {k j : ℕ → ℕ}

lemma fixed_limit (p : Scalar l r) (g : Theory l A φ) (x y : StateWord) (s : ℕ) :
    Tendsto (fun n => readAt l x y n s s) atTop (𝓝 ⟪A.T s (φ y),A.T s (φ x)⟫_ℂ) := by
  rw [g.shifts.2,g.shifts.2,g.products.inner]
  exact (limit p (pair_inj (advance x s).upper (advance y s).upper) long_boxes).const_mul _

variable [CompleteSpace E]

lemma horizontal (p : Scalar l r) (g : Theory l A φ) (x : E) :
    Tendsto (fun n : ℕ => A.T n x) atTop (𝓝 (vacuumPart A x)) := by
  obtain ⟨_,_,v,q⟩ := scalar_gap p
  have a := (time_limit v (q g) 0 x).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  simpa [Function.comp_def] using a

theorem plateau (p : Scalar l r) (g : Theory l A φ) (x y : StateWord)
    (a : Tendsto k atTop atTop) (b : Tendsto j atTop atTop)
    (c : ∀ᶠ n in atTop, k n ≤ n) (d : ∀ᶠ n in atTop, j n ≤ n) :
    Tendsto (fun n => readAt l x y n (k n) (j n)) atTop
      (𝓝 ⟪vacuumPart A (φ y),vacuumPart A (φ x)⟫_ℂ) := by
  obtain ⟨f,h,t⟩ := truncate p x y
  refine diagonal (b:=fun n s => readAt l x y n s s) h (fixed_limit p g x y)
    ((horizontal p g (φ y)).inner (horizontal p g (φ x)) (𝕜:=ℂ)) (fun s => ?_)
  filter_upwards [c,d,t,a.eventually (eventually_ge_atTop s),b.eventually (eventually_ge_atTop s)]
    with n u v w i j'
  exact w s _ _ i u j' v

#print axioms fixed_limit
#print axioms horizontal
#print axioms plateau

end YMCS.Marked.InfiniteBox.Crossing
