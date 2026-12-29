import StripCutWordLimits
/-! Unconditional ordered word limits on fixed spatial rectangles. The number of occupied lattice slices may grow without bound. -/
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
namespace Words
open Mixed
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

variable {T : Tower α w g k R x y} {d : ℕ → ℕ}
    {P : ℕ → ℕ → MatrixEntries} {Q : ℕ → MatrixEntries} {M₁ M₂ : ℕ → ℕ}

variable {U : ℕ → Probes α R x y d}

open ObservationGrid Refinements

def Width (α : ℕ → ℝ) (R : ℝ) (d : ℕ → ℕ) (h : ℝ) :=
  Tendsto (fun i => duration α R i (d i)) atTop (𝓝 h)

theorem fixed_words (v : Profile α w g k G) (p : ∀ i, 0 < α i)
    (e : Tendsto α atTop (𝓝[>] 0)) (q : 0 < g) (r : 0 < R) (u : 0 < x) (l : 0 < y)
    (S : Spectrum (box G R)) (a : Width α R d h) (U : ℕ → Probes α R x y d) :
    ∃ (φ : ℕ → ℕ) (Q : ℕ → MatrixEntries), StrictMono φ ∧
      (∀ j, Live (S.L x y) (Q j) 1) ∧ WordLimits g k U φ h (S.L x y) Q := by
  obtain ⟨T,b⟩ := word_exists p q w k R x y
  obtain ⟨P,c,f⟩ := b.encode p q r U
  obtain ⟨φ,Q,s,j,l⟩ := live_common (T.data v p e r u l) (S.heat x y u l) c
  exact ⟨φ,Q,s,j,word_limits s b p a q r f l⟩

def FixedWords (g : ℝ) (k : ℤ) (G : Period → ℝ) (R : ℝ) (S : Exterior.Spectrum (box G R)) :=
  ∀ (α : ℕ → ℝ), (∀ i, 0 < α i) → Tendsto α atTop (𝓝[>] 0) →
    ∀ x y : ℝ, 0 < x → 0 < y → ∀ d h, Width α R d h → ∀ U : ℕ → Probes α R x y d,
    ∃ (φ : ℕ → ℕ) (Q : ℕ → MatrixEntries), StrictMono φ ∧
      (∀ j, Live (S.L x y) (Q j) 1) ∧ WordLimits g k U φ h (S.L x y) Q

theorem actual_words (k : ℤ) (q : 0 < g) (r : 0 < R) :
    ∃ (G : Period → ℝ) (S : Exterior.Spectrum (box G R)),
      Candidate g k G ∧ TrueLimit g k G ∧ FixedWords g k G R S := by
  obtain ⟨G,v,j,_⟩ := Descent.common_profile k q
  obtain ⟨S⟩ := candidate_spectrum v q r
  exact ⟨G,S,v,j,fun _ a e _ _ b l _ _ => fixed_words (any_profile v j a e) a e q r b l S⟩

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
