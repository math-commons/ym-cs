import PairTangentRank

/-!
# Bounding a selected response using just finite-cube data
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

structure Ready (l : ℕ) (E : ℕ → ℝ) (n : ℕ) (ε : ℝ) : Prop where
  growth : Stable l E n
  pair : Bounds l (2*n) ε

theorem ready (s : Scalar l r) : ∃ E B : ℕ → ℝ,
    Tendsto E atTop (𝓝 0) ∧ Tendsto B atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, Ready l E n (B n) := by
  obtain ⟨E,p,q⟩ := stable s
  obtain ⟨B,t,u⟩ := uniform s
  have w : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n;omega) tendsto_id
  exact ⟨E,_,p,t.comp w,(q.and (w.eventually u)).mono fun _ h => ⟨h.1,h.2⟩⟩

def budget (r : ℕ) (b α ε X Y : ℝ) :=
  r * ((exp (12*α)*Y)^4 - 4*b^3*(X-ε*Y) + 3*b^4)

def allowance (l r n : ℕ) (b α ε C : ℝ) (p : Label) (t s₁ s₂ : ℝ) :=
  budget r b α ε (C*pairView l (layout p t s₁ s₂) (2*(2*n))) (C*cap l (layout p t s₁ s₂) (2*n))

theorem control (w : Probability Q₀) (p : Label) (a : 0 < τ)
    (t : Ready l E n ε) (v : Room (layout p τ s₁ s₂) (2*n)) (b : 0 ≤ u) (i : 0 ≤ C) :
    remainder u (C*‖h.single Q₀ p a‖^2) ≤ allowance l r n u (E n) ε C p τ s₁ s₂ := by
  have y := (abs_le.mp (t.pair.2 (layout_valid p a (v.2 0 0).1 (v.2 0 1).1) v)).2
  have j := mul_le_mul_of_nonneg_left y i
  rw [mul_sub,mul_left_comm C ε] at j
  refine (tangent h w p a u C t.growth v).trans ?_
  rw [allowance,budget,mul_left_comm C (exp _)]
  gcongr
  exact sub_le_comm.mp j

#print axioms ready
#print axioms control

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
