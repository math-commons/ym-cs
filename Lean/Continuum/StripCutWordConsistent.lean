import StripCutWordCompare
import StripCutWordJoint
/-! Compatibility of the selected plane limits under a common empty prefix added to both probes, without a constraint on the limiting padding width beyond finiteness. -/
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
open MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder Classical
open ObservationGrid (Candidate TrueLimit)
variable {g : ℝ} {k : ℤ} {G : Period → ℝ} {α L : ℕ → ℝ}
    {d : ℕ → ℕ} {σ : ℕ → ℕ → ℕ}
    {P : ℕ → ℕ → MatrixEntries} {Z : ℕ → ℝ → Mixed.Table} {E : ℝ → Mixed.Table}
variable {S : Spectrum F} {ρ : FiniteMeasure ℝ}
variable {Q : ℕ → MatrixEntries} {V : Mixed.Table} {τ : ℕ → ℝ} {ι : ℕ → ℕ}
variable {U : Families α R L d}

variable {D : ℕ → ℕ → ℕ} {H : ℕ → ℝ} {W₁ : ∀ j, Families α R L (D j)}

variable {e : ℕ → ℕ} {h' : ℝ} {V₁ V₂ : ℝ → Mixed.Table}
    {Z₁ Z₂ : ℕ → ℝ → Mixed.Table} {ψ₀ : ℕ → ℕ}

theorem plane_compare (a : ∀ i, Local g k U h i φ (Z₁ i))
    (c : ∀ i, Local g k (padded U e) h' i φ (Z₂ i))
    (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0)) (q : 0 < g) (r : 0 < R)
    (w : Width α R d h) (v : Width α R (fun i => d i+e i) h')
    (l : Tendsto L atTop atTop) (s : StrictMono ψ₀)
    (u : Outer Z₁ ψ₀ V₁) (y : Outer Z₂ ψ₀ V₂) (j : 0 < b) :
    V₁ b = V₂ b := by
  funext i t
  refine tendsto_nhds_unique ((u b j i t).congr' ?_) (y b j i t)
  have f := l.comp s.tendsto_atTop
  filter_upwards [f.eventually (eventually_gt_atTop (b+2*h)),
    f.eventually (eventually_gt_atTop (b+2*h'))] with n d₁ d₂
  exact congrFun (congrFun ((a (ψ₀ n)).compare (c (ψ₀ n)) p z q r w v j
    (lt_sub_iff_add_lt.mpr d₁) (lt_sub_iff_add_lt.mpr d₂)) i) t

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
