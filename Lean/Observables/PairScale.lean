import PairWindow

/-!
# A strict ratio of two finite-volume readings suffices at every thermal rank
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

variable {s₁ s₂ : ℝ} {w₁ w₂ : ι → ℝ}
open Choice (Probability)
variable (h : Selected.Model l r d L φ R₀)
variable {Q₀ : Fin d → ℝ} {i : Fin d}

variable {X Y X₀ Y₀ : ℝ}

theorem ratio_test (t : Tendsto D U (𝓝 0)) (x : 0 < X) (y : 0 ≤ Y)
    (g : ((r:ℝ)-1)^3 * Y^4 < (r:ℝ)^3 * X^4)
    (w : ∃ᶠ n in atTop, Window U l n p₀ w₀ w₁ w₂ D X Y) (v : Probability Q₀) : h.Physical Q₀ := by
  have m : Margin r X Y := by
    have j : 0 < r := Nat.cast_pos.mp (rank_pos h)
    rcases (show 1 ≤ r from j).eq_or_lt with q|q
    · rw [← q];exact ratio_one x Y
    exact (ratio_many (by exact_mod_cast q) x Y).mpr g
  obtain ⟨_,_,_,a,b⟩ := windows h.scalar t y m w
  exact pass_all h a b v

lemma scaled_cap (p : 0 ≤ C) (P : Plan m) (l n : ℕ) :
    C*cap l P n = √(√(C^4*‖FiniteRead.octet l P n‖)) := by
  rw [← cap_power,← mul_pow,show 4=2*2 by decide,pow_mul,Real.sqrt_sq (sq_nonneg _),
    Real.sqrt_sq (mul_nonneg p (cap_nn ..))]

def Matches (U : Filter ι) (l : ℕ) (p : Label) (t x₁ x₂ D : ι → ℝ) (z : ℝ) :=
  ∃ᶠ n in atTop, (∀ᶠ i in U, 0 < t i ∧ Room (layout p (t i) (x₁ i) (x₂ i)) (2*n) ∧ 0 ≤ D i) ∧
    Tendsto (fun i => D i * pairView l (layout p (t i) (x₁ i) (x₂ i)) (2*(2*n))) U (𝓝 z) ∧
    Tendsto (fun i => D i ^ 4 * ‖FiniteRead.octet l (layout p (t i) (x₁ i) (x₂ i)) (2*n)‖) U (𝓝 (z^4))

lemma cap_limit (y : 0 ≤ z) (i : ∀ᶠ j in U, 0 ≤ D j)
    (t : Tendsto (fun j => D j ^ 4 * ‖FiniteRead.octet l (A j) n‖) U (𝓝 (z^4))) :
    Tendsto (fun j => D j * cap l (A j) n) U (𝓝 z) := by
  have v := t.sqrt.sqrt
  rw [show 4=2*2 by decide,pow_mul,Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq y] at v
  exact v.congr' (i.mono fun _ j => (scaled_cap j _ _ _).symm)

#print axioms ratio_test
#print axioms scaled_cap
#print axioms cap_limit

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
