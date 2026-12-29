import WickFixed

/-!
# The two successive error estimates for a fixed-shape Wick test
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

lemma Maxwell.cost (w : Maxwell I d₁ l n R₁) (r : ℕ) (α ε : ℝ) :
    Tendsto (fun j => allowance l r n Wick.coefficient α ε (d₁ j ^ 6) mixed
      (d₁ j / 2) (R₁*d₁ j) (R₁*d₁ j)) I
      (𝓝 (budget r Wick.coefficient α ε Wick.coefficient (Wick.root R₁))) := by
  have v := w.two
  rw [Wick.single] at v
  have y := ((budget_continuous r Wick.coefficient α ε).tendsto
    (Wick.coefficient,Wick.root R₁)).comp (v.prodMk_nhds w.cap)
  simp only [Function.comp_def,cluster] at y
  unfold allowance
  exact y

lemma combined_limit (r : ℕ) (f : Tendsto E atTop (𝓝 0)) (g : Tendsto B atTop (𝓝 0))
    (v : Tendsto N₁ U atTop) (c : Tendsto R₂ U atTop) :
    Tendsto (fun j => budget r Wick.coefficient (E (N₁ j)) (B (N₁ j)) Wick.coefficient
      (Wick.root (R₂ j))) U (𝓝 0) := by
  let z := Wick.coefficient
  have a := Wick.root_limit.comp c
  have t := ((((f.comp v).const_mul 12).rexp.mul a).pow 4).sub
    ((((g.comp v).mul a).const_sub z).const_mul (4*z^3))
  have b := (t.add_const (3*z^4)).const_mul (r:ℝ)
  rw [mul_zero,exp_zero,one_mul,zero_mul,sub_zero,show Wick.coefficient^4 -
    4*z^3*z+3*z^4=0 by change z^4-4*z^3*z+3*z^4=0;ring,mul_zero] at b
  exact b

def WickTest (I : Filter κ) (d : κ → ℝ) (l : ℕ) :=
  ∀ m : ℕ, ∃ n R, m ≤ n ∧ (m:ℝ) ≤ R ∧ Maxwell I d l n R

#print axioms Maxwell.cost
#print axioms combined_limit

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
