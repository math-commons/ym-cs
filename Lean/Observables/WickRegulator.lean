import WickSingleTest

/-!
# Regulated pair and octet on a common mesh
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

def expected (R : ℝ) := (Wick.prediction Wick.center R,Wick.octet R)

def readings (l n : ℕ) (R t : ℝ) :=
  (t^6*pairView l (cluster R t) (2*(2*n)), t^24*‖FiniteRead.octet l (cluster R t) (2*n)‖)

def recorded (l n : ℕ) (R t : ℝ) (w : Mesh 1) :=
  (t^6*cubePair l (cluster R t) (2*(2*n)) w,
    t^24*‖observation l (cluster R t) (2*n) (2*n) (2*n) univ w‖)

lemma recorded_limit (l : ℕ) (b : 0 < R₁) (i : 0 < n) (p : ∀ᶠ j in I, 0 < d₁ j)
    (z : Tendsto d₁ I (𝓝 0)) :
    ∀ᶠ j in I, Tendsto (recorded l n R₁ (d₁ j)) BoxControl.fine
      (𝓝 (readings l n R₁ (d₁ j))) := by
  filter_upwards [p,cluster_room b i p z] with j y a
  have h : Valid (cluster R₁ (d₁ j)) :=
    layout_valid mixed (half_pos y) (mul_pos b y) (mul_pos b y)
  exact ((read_cube l h (a.mono (by omega : 2*n ≤ 2*(2*n)))).const_mul _).prodMk_nhds
    ((octet_limit l h a).norm.const_mul _)

lemma readings_iff : Maxwell I d₁ l n R₁ ↔
    Tendsto (fun j => readings l n R₁ (d₁ j)) I (𝓝 (expected R₁)) :=
  ⟨fun w => w.two.prodMk_nhds w.eight,fun a => ⟨a.fst_nhds,a.snd_nhds⟩⟩

#print axioms recorded_limit
#print axioms readings_iff

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
