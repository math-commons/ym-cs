import PairEvery
import WickSquare

/-!
# A fixed shape of two or eight mixed clovers before changing the aspect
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

def cluster (R t : ℝ) := layout mixed (t/2) (R*t) (R*t)

lemma cluster_room (b : 0 < R₁) (i : 0 < n) (p : ∀ᶠ j in I, 0 < d₁ j)
    (z : Tendsto d₁ I (𝓝 0)) :
    ∀ᶠ j in I, Room (cluster R₁ (d₁ j)) (2*n) := by
  have f := z.div_const 2
  have g := z.const_mul R₁
  have a : 0 < ((2*n:ℕ):ℝ)/3 := by positivity
  rw [zero_div] at f
  rw [mul_zero] at g
  filter_upwards [p,f.eventually (gt_mem_nhds a),g.eventually (gt_mem_nhds a)]
    with j t h k
  refine ⟨by omega,fun _ x => ?_⟩
  fin_cases x <;> first | exact ⟨mul_pos b t,k⟩ | exact ⟨half_pos t,h⟩

structure Maxwell (I : Filter κ) (d : κ → ℝ) (l n : ℕ) (R : ℝ) : Prop where
  two : Tendsto (fun j => d j ^ 6 * pairView l (cluster R (d j)) (2*(2*n))) I
    (𝓝 (Wick.prediction Wick.center R))
  eight : Tendsto (fun j => d j ^ 24 * ‖FiniteRead.octet l (cluster R (d j)) (2*n)‖) I
    (𝓝 (Wick.octet R))

lemma Maxwell.cap (w : Maxwell I d₁ l n R₁) :
    Tendsto (fun j => d₁ j ^ 6 * Eight.cap l (cluster R₁ (d₁ j)) (2*n)) I (𝓝 (Wick.root R₁)) := by
  refine w.eight.sqrt.sqrt.congr fun j => ?_
  rw [scaled_cap (by positivity : 0 ≤ d₁ j ^ 6),← pow_mul]

#print axioms cluster_room
#print axioms Maxwell.cap

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
