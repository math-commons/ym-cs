import PairMixture

/-!
# A quartic tangent inequality for probability weights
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

def remainder (b x : ℝ) := x^4 - 4*b^3*x + 3*b^4

lemma splitting (b x : ℝ) :
    remainder b x = (x-b)^2 * ((x+b)^2 + 2*b^2) := by
  unfold remainder;ring

lemma remainder_nn (b x : ℝ) : 0 ≤ remainder b x := by
  rw [splitting]
  positivity

lemma power_four (a : 0 ≤ u) (b : 0 ≤ v) : (v-u)^4 ≤ remainder u v := by
  rw [show 4=2*2 by decide,pow_mul,splitting]
  rw [sq ((v-u)^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  nlinarith only [sq_nonneg u,mul_nonneg a b]

lemma remainders (w : Probability Q₀) (f : Fin d → ℝ) (b : ℝ) :
    ∑ i, Q₀ i * remainder b (f i) =
      (∑ i, Q₀ i * (f i)^4) - 4*b^3*(∑ i, Q₀ i * f i) + 3*b^4 := by
  simp only [remainder,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
    ← sum_mul,w.2,one_mul]
  rw [mul_sum]
  congr 1
  congr 1
  exact sum_congr rfl fun _ _ => by ring

lemma mean_fourth (w : Probability Q₀) (f : Fin d → ℝ) :
    (∑ i, Q₀ i * f i)^4 ≤ ∑ i, Q₀ i * (f i)^4 := by
  let z := ∑ i, Q₀ i * f i
  have a : 0 ≤ ∑ i, Q₀ i * remainder z (f i) :=
    sum_nonneg fun i _ => mul_nonneg (w.1 i) (remainder_nn ..)
  rw [remainders w] at a
  unfold z at a
  linarith only [a]

#print axioms splitting
#print axioms remainder_nn
#print axioms power_four
#print axioms remainders
#print axioms mean_fourth

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
