import StripCutWordBandPulseFrame
import StripCutWordBandNormalized
/-! Uniform microscopic first and second derivative bounds at fixed positive separation for every bounded signed word. -/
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
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u : Word A B d} {P : WilsonSlice.Mat H.J}

lemma speed_limit (p : 0 ≤ β) (k : ℤ) (u : Word A B d) (m s : ℕ) :
    Tendsto (fun j => speed s (lattice β k j u m s)) atTop
      (𝓝 (speed s (short β k u m s))) :=
  ((short_limit p k u m s _).sub (short_limit p k u m s _)).const_mul (s:ℝ)

lemma energy_limit (p : 0 ≤ β) (k : ℤ) (u : Word A B d) (m s : ℕ) :
    Tendsto (fun j => energy s (lattice β k j u m s)) atTop
      (𝓝 (energy s (short β k u m s))) := by
  have t := short_limit p k u m s
  exact (((t _).add (t _)).sub ((t _).const_mul 2)).const_mul ((s:ℝ)^2)

lemma short_sq (p : 0 ≤ β) (k : ℤ) (u : Word A B d) (m : ℕ) (r : 0 < s) :
    speed s (short β k u m s)^2 ≤ energy s (short β k u m s) :=
  le_of_tendsto_of_tendsto ((speed_limit p k u m s).pow 2) (energy_limit p k u m s)
    (.of_forall fun j => lattice_sq p k j u m r)

lemma midpoint_pos (p : 0 ≤ β) (k : ℤ) (u : Word A B d) (m : ℕ) (r : 0 < s) :
    0 ≤ short β k u m s (2*s-1) := by
  refine ge_of_tendsto (short_limit p k u _ _ _) (.of_forall fun j => ?_)
  obtain ⟨H,P,e⟩ := frame_exists p k j u
  rw [e.edge m (by omega : 2*s-1 ≤ 4*s-1) r,← edge_trace]
  exact div_nonneg (reflected_nonneg _ _ _ _) (e.pos p _ _ _).le

theorem universal (p : 0 ≤ β) (k : ℤ) (u : Word A B d) (m : ℕ) (r : 0 < s) :
    let F := short β k u m s
    |speed s F| ≤ 1 ∧ speed s F ^ 2 ≤ energy s F ∧ energy s F ≤ 2 := by
  have a : short β k u m s (s-1) ≤ 1 := entry_le_one p k u _ _
  have b : short β k u m s (3*s-1) ≤ 1 := entry_le_one p k u _ _
  have c := midpoint_pos p k u m r
  have v := short_compare p k u m r
  refine ⟨abs_le.mpr ⟨?_,?_⟩,short_sq p k u m r,?_⟩
  · linarith only [v.ahead,b,c]
  · linarith only [v.behind,a,c]
  · linarith only [v.smooth,a,b,c]

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
