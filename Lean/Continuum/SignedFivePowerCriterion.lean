import SignedFiveMovingRead
/-! A moving power comparison is sufficient at the midpoint samples. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {ε w : ℝ} {X : Samples n}

variable {ι : Type} {G₁ : Filter ι} {Q : ι → Mesh 1} {u₁ : ι → ℝ}

open MarkFlow
variable {o : ℕ+} {θ φ τ : ℝ} {z : ℂ}

variable {δ : ℝ} {P : Mesh 1 → Prop} {Y₁ : ι → ℝ → ℂ}

variable {G₂ : Filter ι} {H : ι → ι} {T U : ι → ℂ}

variable {R R₁ : Selection}

variable {A : ℕ → Mesh 1} {D₀ : ℕ → ℝ}

theorem moving_suffices (k : ℤ) (u₀ : 0 < δ) (p : 0 < τ) (m₀ : 1 < o.val)
    (a : 0 < θ) (v₁ : θ < 1) {g r : ℝ} (hg : 0 < g) (hr : 0 < r)
    (h₁ : FirstPower (IsMidpoint δ) o θ k.natAbs (activeRoute o p o.val θ) (activeRoute 1 p o.val θ))
    (h₂ : ProductPower (IsMidpoint δ) o θ k.natAbs (activeRoute o p o.val θ)) :
    FixedTorusLimit g k r :=
  (midpoint_criterion k u₀ p m₀ a v₁ hg hr).mpr ⟨h₁.limit,h₂.limit⟩

theorem power_and_response (k : ℤ) (u₀ : 0 < δ) (p : 0 < τ) (m₀ : 1 < o.val)
    (a : 0 < θ) (v₁ : θ < φ) (b₀ : φ < 1) (y : 0 < j) {g r : ℝ} (hg : 0 < g) (hr : 0 < r)
    (h₁ : FirstPower ExactCount o θ k.natAbs (activeRoute o p o.val θ) (activeRoute 1 p o.val θ))
    (h₂ : ProductPower ExactCount o θ k.natAbs (activeRoute o p o.val θ))
    (e : FiniteTests (IsMidpoint δ) o φ k.natAbs (activeRoute o p o.val θ) (activeRoute 1 p o.val θ) j) :
    FixedTorusLimit g k r :=
  (finite_criterion k u₀ p m₀ a v₁ b₀ y hg hr).mpr ⟨⟨h₁.limit,h₂.limit⟩,e⟩

end YMCS.Marked.Shell.LocalPhase
end
