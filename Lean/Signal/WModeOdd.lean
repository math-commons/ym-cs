import WModeDetect
/-! Fixed odd modes on the continuum torus from a uniform lower bound on a localized contrast. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open scoped InnerProductSpace
variable {N : Shape} {k : ℕ}

open Time.Separation
variable {M : ℕ → Shape} {b : ℕ → ℝ} {L : ℕ → ℕ → ℕ} {θ : ℝ} {R : Responses}
    (A : TorusLimit M b k L θ R) {p : ℕ} {x : ℕ → ℤ} {t : ℝ}

def ActiveMode (R : Responses) (p : ℕ) (m : Index) (c d δ : ℝ) :=
  Odd (m 0) ∧ ContinuousOn (curve R p m) (Set.Ioo 0 1) ∧
    (∀ t ∈ Set.Ioo (0:ℝ) 1, 0 ≤ curve R p m t) ∧
    ∃ t ∈ Set.Icc c d, δ ≤ increase R p m t

theorem odd_response (F : C(Area,ℂ)) (f : ∀ x, ‖contrast F x‖ ≤ 1)
    (θ : ℝ) {c d ε : ℝ} (l : 0 < c) (v : c ≤ d) (w : d < 1/2) (e : 0 < ε) :
    ∃ (S : Finset Index) (δ : ℝ), 0 < δ ∧ (∀ m ∈ S, Odd (m 0)) ∧
      ∀ {M : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {L : ℕ → ℕ → ℕ} {R : Responses} {p : ℕ},
      TorusLimit M b k L θ R → (∃ᶠ i in atTop, Evidence M b k L p F c d ε i) →
      ∃ m ∈ S, ActiveMode R p m c d δ := by
  obtain ⟨S,δ,g⟩ := odd_band F f θ l (v.trans w.le) e
  refine ⟨S,δ,g.1,g.2.1,?_⟩
  intro M b k L R p u h
  obtain ⟨m,j,y⟩ := detect u g l (by linarith only [v,w]) h
  exact ⟨m,j,g.2.1 m j,(u.continuous p p _ _).sub continuousOn_const,fun _ => curve_pos u p m,y⟩

#print axioms odd_response

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
