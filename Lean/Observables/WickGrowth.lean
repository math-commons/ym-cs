import WickUniform

/-!
# The uniform nonzero coefficient implies activity and a sharp mass in every selection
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

theorem wick_selected (a : WickTest I d₁ l) (p : ∀ j, 0 < d₁ j)
    (z : Tendsto d₁ I (𝓝 0)) {q : κ → Fin d → ℝ} (w : ∀ j, Probability (q j)) :
    Tendsto (fun j => d₁ j ^ 6 * ‖h.single (q j) mixed (half_pos (p j))‖^2) I
      (𝓝 (3/(16*π^2))) := by
  rw [← Wick.explicit]
  exact Metric.tendsto_nhds.mpr fun _ e =>
    (wick_uniform h a (.of_forall p) z e).mono fun j b => b _ _ (w j)

theorem wick_physical [I.NeBot] (a : WickTest I d₁ l) (p : ∀ᶠ j in I, 0 < d₁ j)
    (z : Tendsto d₁ I (𝓝 0)) (w : Probability Q₀) : h.Physical Q₀ := by
  have y := Wick.coefficient_pos
  have v := (z.pow 6).mul_const (‖h.single Q₀ mixed one_pos‖^2)
  rw [zero_pow (by decide : 6 ≠ 0),zero_mul] at v
  obtain ⟨j,b,c,t⟩ := (p.and ((wick_uniform h a p z (half_pos y)).and
    (v.eventually (gt_mem_nhds (half_pos y))))).exists
  have u := c (half_pos b) Q₀ w
  rw [Real.dist_eq,abs_lt] at u
  apply drop h mixed (half_pos b)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ d₁ j ^ 6 by positivity)
  linarith only [t,u.1]

#print axioms wick_selected
#print axioms wick_physical

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
