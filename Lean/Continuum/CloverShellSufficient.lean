import CloverShellCriterion
/-! A stronger sufficient test compares actual densities after subtracting both the ultraviolet reference and the lower marginals. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}
variable {J A : Set (Site N)} {C E : ℝ}
variable {ε : ℝ} {c : Fin n → Site N}
variable {l : Fin n} {b : Fin n → Site M} {w v' : Axis → ℤ}
variable {P Q : Tiles n → ℂ} {M₁ : Tiles 1 → ℂ}
variable {G μ : Fin n → Tiles 1 → ℂ}
variable {ι : Type*} {l₀ : Filter ι} {A : ι → Tiles n → ℂ} {e : Tiles n → ℝ}

def FirstCost (k : ℤ) := ∀ L ∈ sizes, Matched (approach thermalNode L) (firstLaw k) envelope

def ProductCost (k : ℤ) := ∀ n : ℕ, 2 ≤ n → ∀ X ∈ separated n,
  Matched (approach fieldNode X) (nthLaw k) envelopeN

theorem estimate_one (h : FirstCost k) : StepOne k := fun L b =>
  compare (first_cont k) (probe_cont (diag 0)) envelope_cont (probe_envelope _) (h L b)

theorem estimate_two (h : ProductCost k) : StepTwo k := fun n t p X b =>
  compare (nth_cont k) (tensor_cont p) (envelopeN_cont _) (tensor_envelope p) (h n t X b)

theorem by_cost (a : 0 < g) (b : 0 < R) (h : FirstCost k) (d : ProductCost k) :
    FixedTorusLimit g k R :=
  (fixed_space k a b).mpr ⟨estimate_one h,estimate_two d⟩

end YMCS.Marked.Shell
end
