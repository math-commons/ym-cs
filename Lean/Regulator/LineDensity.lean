import LineWhitening
import FeedIdentity
import GaugeLattice
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)

namespace Moving
variable (i j k : Slot l M)

variable {m Λ D₁ q J₀ : ℝ}

open YMCS.Vertices YMCS.Ward Conversion
variable {m₁ H₁ : ℝ} (s₁ : Scale l m₁ H₁) (P₁ : Parameters)
  (X₁ : Modes l M) (a₁ : ℝ)
  {k₁ : ℤ} {z : ℝ}
  {F₀ : Field (fine l M) → ℝ} {V₀ : Field M}
  {U₁ : Field (fine l M)} {g₁ : Frames M}
  (W₁ : Form (bare l M τ F₀ V₀ U₁))
  (W₂ : Form (bare l M τ F₀ (rotate g₁ V₀) (rotate (expand l M g₁) U₁)))
  (hc : Previous F₀ U₁ g₁)
variable {D₂ : Domain (fine l M)} {incoming : AnalyticHistory.Family (fine l M)}
  (inv : Invariant D₂ (t/2) incoming)

def localInterior (D : Domain M) (r : ℝ) (V : Field M) :=
  ∀ᶠ U in 𝓝 V, U ∈ D.carrier ∧ Box (Link.angular r U)

lemma local_interior (D : Domain M) (r : ℝ) :
    ∀ᶠ V in 𝓝 (1 : Field M), localInterior D r V :=
  eventually_eventually_nhds.mpr ((show ∀ᶠ U in 𝓝 1, U ∈ D.carrier from D.near).and
    (Link.inside r))

def pairedValue (V : Field M) (U : Field (fine l M))
    (W : Form (bare l M τ F₀ V U)) (k : ℤ) (t b z : ℝ)
    (Y : AnalyticHistory.Family (fine l M)) (x : Slot l M → ℝ) :=
  physicalFactor (bare l M τ F₀ V U) k U b z (HighForm.root W.symm) x *
    Complex.exp (sumAt Y (Link.angular (t/2)
      (displace l M U (injection (HighForm.root W.symm) z x).ofLp)))

include inv in
lemma displaced_history
    (p : localInterior D₂ (t/2) U₁)
    (q₁ : localInterior D₂ (t/2) (rotate (expand l M g₁) U₁)) :
    ∀ᶠ y : Space2 l M in 𝓝 0,
      sumAt incoming (Link.angular (t/2)
        (rotate (expand l M g₁) (displace l M U₁ y.ofLp))) =
      sumAt incoming (Link.angular (t/2) (displace l M U₁ y.ofLp)) := by
  have o : Continuous (rotate (expand l M g₁)) := by unfold rotate; fun_prop
  have d := at_displaced U₁
  filter_upwards [d.eventually p,((o.tendsto U₁).comp d).eventually q₁] with Y a b
  exact sum_congr rfl fun i _ =>
    inv _ _ ⟨b.2,a.2,expand l M g₁,_,a.1,b.1,rfl,rfl⟩ i

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
