import PairCorners

/-!
# The centered octet after both translations
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

variable {u v : ℝ}

open Free
variable {a b c d : ℕ}
open BoxControl (small quoted)
open LimitRank (Fast pref)
variable {z μ : ℝ} {E : ℕ → ℝ}


variable {q o : ℕ}

open Elementary (atom upright mixed diagonal signal mixed_sign diagonal_sign)
variable {p₀ : Label} {τ : ℝ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {φ : StateWord → V} {L : CommonTime.Flow V}

variable {c₀ : Span}

open Space (axis)
open Multiples (profile merge)
open FourStrip (Rel)
open scoped NNReal
variable {e : Fin q ≃ T × Fin m}

variable [CompleteSpace V]
variable {B : ℕ → ℝ} {w₀ : ι → ℝ}

open FourStrip (stack)
variable {i₀ j₀ : Axis} {P₀ : Plan q}

variable {R₀ : V →L[ℂ] V →L[ℂ] V}

lemma centered_cube (p : Label) (τ u v : ℝ) :
    signedCopies (layout p τ u v) (index cubeIndex) =
      shift (duplicate (duplicate (Elementary.upright p τ) 1 (2*v)) 0 (2*u)) ![-u,-v,0] := by
  refine congrArg₂ Plan.mk (cube_labels p τ u v) ?_
  funext i j
  fin_cases i <;> fin_cases j
  · change (u:ℝ) = 0 + 0 + 2*u + (-u)
    ring
  · change (v:ℝ) = 0 + 2*v + 0 + (-v)
    ring
  · change (τ:ℝ) = τ + 0 + 0 + 0
    ring
  · change (u:ℝ) = 0 + 0 + 2*u + (-u)
    ring
  · change (v:ℝ) = 0 + 2*v + 0 + (-v)
    ring
  · change (-τ:ℝ) = (-τ) + 0 + 0 + 0
    ring
  · change (u:ℝ) = 0 + 2*u + (-u)
    ring
  · change (-v:ℝ) = 0 + 0 + (-v)
    ring
  · change (τ:ℝ) = τ + 0 + 0
    ring
  · change (u:ℝ) = 0 + 2*u + (-u)
    ring
  · change (-v:ℝ) = 0 + 0 + (-v)
    ring
  · change (-τ:ℝ) = (-τ) + 0 + 0
    ring
  · change (-u:ℝ) = 0 + 0 + (-u)
    ring
  · change (v:ℝ) = 0 + 2*v + (-v)
    ring
  · change (τ:ℝ) = τ + 0 + 0
    ring
  · change (-u:ℝ) = 0 + 0 + (-u)
    ring
  · change (v:ℝ) = 0 + 2*v + (-v)
    ring
  · change (-τ:ℝ) = (-τ) + 0 + 0
    ring
  · change (-u:ℝ) = 0 + (-u)
    ring
  · change (-v:ℝ) = 0 + (-v)
    ring
  · change (τ:ℝ) = τ + 0
    ring
  · change (-u:ℝ) = 0 + (-u)
    ring
  · change (-v:ℝ) = 0 + (-v)
    ring
  · change (-τ:ℝ) = (-τ) + 0
    ring

#print axioms centered_cube

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
