import CloverShellExact
/-! Two sufficient transport estimates imply the full moving fixed-torus continuum theorem for every positive coupling and reference scale. -/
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

def MovingOne (k : ℤ) := ∀ L ∈ sizes, Relocated (approach thermalNode L) (firstLaw k)
  envelope (probe (diag 0))

def MovingAll (k : ℤ) := ∀ n : ℕ, 2 ≤ n → ∀ p : Fin n → Label, ∀ X ∈ separated n,
  Relocated (approach fieldNode X) (nthLaw k) envelopeN (tensor p)

theorem by_transport (a : 0 < g) (b : 0 < R) (h : MovingOne k) (d : MovingAll k) :
    FixedTorusLimit g k R := by
  rw [fixed_space k a b]
  refine ⟨fun L u => ?_,fun n q p X t => ?_⟩
  · exact moving_compare (first_cont k) (probe_cont (diag 0)) envelope_cont
      (probe_envelope _) (h L u)
  exact moving_compare (nth_cont k) (tensor_cont p) (envelopeN_cont _) (tensor_envelope p)
    (d n q p X t)

end YMCS.Marked.Shell
end
