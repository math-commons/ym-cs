import StripCutMixLimits
/-! Fixed spatial torus. One subsequence for the entire table, all positive times and all complex superpositions. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Mixed
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open ObservationGrid (cell roundSize raster round_side Candidate Profile)
open Vacuum.Forest (count)
open scoped Classical
variable {H : Panel} {c δ : ℝ} {m : ℕ}

variable {g β : ℝ} {k : ℤ} {A B : ℕ} {α w : ℕ → ℝ} {G : Period → ℝ}

open Matrix MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
variable {N : Shape} {I J : Type} [Fintype I] [Fintype J]

variable {T : Tower α w g k R x y} {U : ℕ → Tests α R x y}
    {P : ℕ → ℕ → MatrixEntries} {Q : ℕ → MatrixEntries} {M₁ M₂ : ℕ → ℕ}

open ObservationGrid Refinements

theorem fixed_mixed (v : Profile α w g k G) (p : ∀ i, 0 < α i)
    (e : Tendsto α atTop (𝓝[>] 0)) (q : 0 < g) (r : 0 < R) (u : 0 < x) (h : 0 < y)
    (S : Spectrum (box G R)) (U : ℕ → Tests α R x y) :
    ∃ (φ : ℕ → ℕ) (Q : ℕ → MatrixEntries), StrictMono φ ∧
      (∀ j, Bounded (Q j) 1) ∧ Limits g k U φ (S.L x y) Q := by
  obtain ⟨T,b⟩ := mixed_exists p q w k R x y
  obtain ⟨P,a,d⟩ := b.encode p q r U
  obtain ⟨φ,Q,s,j,l⟩ := common (T.data v p e r u h) (S.heat x y u h) a
  exact ⟨φ,Q,s,j,limits s b p e q r d l⟩

def Fixed (g : ℝ) (k : ℤ) (G : Period → ℝ) (R : ℝ) (S : Exterior.Spectrum (box G R)) :=
  ∀ (α : ℕ → ℝ), (∀ i, 0 < α i) → Tendsto α atTop (𝓝[>] 0) →
    ∀ x y : ℝ, 0 < x → 0 < y → ∀ U : ℕ → Tests α R x y,
    ∃ (φ : ℕ → ℕ) (Q : ℕ → MatrixEntries), StrictMono φ ∧
      (∀ j, Bounded (Q j) 1) ∧ Limits g k U φ (S.L x y) Q

theorem actual_mixed (k : ℤ) (q : 0 < g) (r : 0 < R) :
    ∃ (G : Period → ℝ) (S : Exterior.Spectrum (box G R)),
      Candidate g k G ∧ TrueLimit g k G ∧ Fixed g k G R S := by
  obtain ⟨G,v,d,_⟩ := Descent.common_profile k q
  obtain ⟨S⟩ := candidate_spectrum v q r
  exact ⟨G,S,v,d,fun _ a e _ _ h l => fixed_mixed (any_profile v d a e) a e q r h l S⟩

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
