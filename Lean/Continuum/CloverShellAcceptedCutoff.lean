import CloverShellAcceptedParentLimit
/-! Choose one measurable integration chain per aligned mesh for all insertions. Only its terminal flat integral is evaluated. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}
variable {A : Channel N M} {t : ℝ} {u v : Field N → ℝ}
open Unpaired
variable {q : Mesh 1} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q R₂ : ι → Mesh 1}
variable {m₀ : ℕ+} {B C E K₀ σ D₀ V ρ : ℝ}
open Torus.ObservationGrid (Recipe)
variable {Z₁ Z₂ : ℂ} {j : ℕ} {s : Mesh 1}
variable {A₁ : Channel q.sides M} {A₂ : Channel s.sides M}
variable {T₁ : Field q.sides → ℂ} {T₂ : Field s.sides → ℂ}
variable {d : ℝ} {u₀ : Comparison.Budget}
variable {θ : ℝ} {o : Mesh 1}
variable {H₀ : ℕ} {P₀ : ℝ}

def Available (p : Setup l τ k) (m₀ : ℕ+) (ρ θ : ℝ) (q : Mesh 1)
    (A : Channel q.sides (parentAt l θ q).sides) :=
  Imposed p ρ (beta 1 (parentAt l θ q).a) q A ∧
    ∃ J, Eligible p m₀ ρ (gridDepth l.val θ q) (beta 1 (parentAt l θ q).a) q J A

def stoppedRead (p : Setup l τ k) (m₀ : ℕ+) (ρ θ : ℝ) (q : Mesh 1) (T : Field q.sides → ℂ) :=
  if h : ∃ A, Available p m₀ ρ θ q A then retainedRead p q h.choose T else 0

theorem available (r : Regime p m₀ ρ) (tr : Tracing p γ D P₀ H₀)
    (a : 0 ≤ θ) (c : θ < 1) (w : L ∈ sizes)
    (x : Tendsto Q G (approach thermalNode L)) (d : ∀ᶠ i in G, Divisible l θ (Q i)) :
    ∀ᶠ i in G, ∃ A, Available p m₀ ρ θ (Q i) A := by
  have g : 1 < l.val := r.two
  have y := parent_limit g a c w x d
  filter_upwards [y.eventually (r.funded w),parent_good g a c w x d] with i t u
  obtain ⟨J,A,_,e,g⟩ := t.install r tr u
  exact ⟨A,g,J,e⟩

end MarkFlow

end YMCS.Marked.Shell
end
