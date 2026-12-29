import PeakFourthPolar
/-!
# It suffices to estimate only the nonlinear angular remainder of a single increment
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}
variable {g₀ g₁ f₀ f₁ : SU}
variable {T : Finset (Site M)}
open Filter
open scoped Topology

variable {γ : Frames M} {e : Site M × Axis} {P₀ : List (Axis × Bool)}
variable {v₀ w₀ : Lattice.Uniform M}
open YMCS.Ward.Path
variable {c₀ : ℝ}
variable {C : Schur.Cov M} {β τ : ℝ}
def RemainderBound (C : Schur.Cov M) (A₀ : Field M → ℝ) (r J : ℝ) :=
  ∀ (U Y W : Field M) (e : Site M × Axis), RootChart U e.1 r →
    ∀ d, 0 ≤ d → d ≤ 2*r^4 → AtEdge U Y W e d →
      A₀ W - A₀ Y ≤ linearEnergy C (Vacuum.coord W) - linearEnergy C (Vacuum.coord Y) + J*r^4*d

theorem RemainderBound.root (a : RemainderBound C A₀ r J)
    (q : Fourth C K) (hk : 0 ≤ K) (hr : 0 < r) (sm : r ≤ 1/300) :
    RootLaw (plaquettePaths C) A₀ r (2652003600*K+J) := by
  intro U Y W e p a₀ d hd low z
  have h₁ := q.angularWork_le hk p a₀ hr sm low z z.before
  have h₂ := q.angularWork_le hk p a₀ hr sm low z z.after
  have h₃ := a U Y W e p d hd low z
  rw [z.polar] at h₃
  linarith only [h₁,h₂,h₃]

#print axioms RemainderBound.root

end YMCS.Peak.Lattice
