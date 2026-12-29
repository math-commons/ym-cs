import WickAll

/-!
# One thermal geometry and one fixed shape per marked volume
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

open Choice (Probability)
variable (h : Selected.Model l r d L φ R₀)
variable {Q₀ : Fin d → ℝ} {i : Fin d}

variable {X Y X₀ Y₀ : ℝ}

variable {R₁ : ℝ} {N₁ : ι → ℕ} {R₂ : ι → ℝ}
variable {κ : Type} {I : Filter κ} {d₁ : κ → ℝ}

theorem one_shape {S t : ℝ} (i : 0 < S)
    (a : OneSquare.Thin.Two 1 l S t (r+1/2) ↔ Scalar l r)
    (b : OneSquare.Thin.Two 1 l S t (r+1/2)) :
    ∃ N : ℕ, ∃ R : ℝ, ∀ n ≥ N, ∀ v ≥ R,
      ∀ {κ : Type} {I : Filter κ} [I.NeBot] {d : κ → ℝ},
        (∀ᶠ j in I, 0 < d j) → Tendsto d I (𝓝 0) → OnMeshes I d l n v → Live l r := by
  have s := a.mp b
  obtain ⟨N,R,E,B,f⟩ := screen s
  refine ⟨N,max S R,fun n y v z => ?_⟩
  obtain ⟨g,h⟩ := f n y v ((le_max_right ..).trans z)
  intro κ I _ d p t' w
  exact all_live s g (h p t' ((mesh_iff (i.trans_le ((le_max_left ..).trans z))
    g.growth.pos p t').mp w))

theorem threshold (o : 0 < r) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ l : ℕ, ∀ S : ℝ, 0 < S →
      OneSquare.Thin.Two 1 l S t (r+1/2) →
      ∃ N : ℕ, ∃ R : ℝ, ∀ n ≥ N, ∀ v ≥ R,
        ∀ {κ : Type} {I : Filter κ} [I.NeBot] {d : κ → ℝ},
          (∀ᶠ j in I, 0 < d j) → Tendsto d I (𝓝 0) → OnMeshes I d l n v → Live l r := by
  filter_upwards [OneSquare.Thin.scalar_exact o (show (r:ℝ) < r+1/2 by linarith)
    (by linarith)] with t h
  exact fun l S i b => one_shape i (h l S i) b

#print axioms one_shape
#print axioms threshold

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
