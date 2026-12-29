import SignedFiveOutcomeBox
import SignedFiveSpanLimit
/-! The same asymptotic variation bound holds uniformly at the output of the full history. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths Torus.Schur.Estimate
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {o : ℕ+} {v ρ t : ℝ} {R d : ℕ}
variable {x y z : Site N} {U V : Field N} {W : Field M}

variable {H : Comparison.Test N} {Y : Site N → Comparison.Test N}
variable {E : Finset (Site N)} {B : ℝ}

variable {A : Site M → Comparison.Test M} {D : Finset (Site M)}
variable {g : Comparison.Test M} {i : Site M}

open MarkFlow
variable {q : Mesh 1} {s K c τ : ℝ} {j n w : ℕ}
variable {T : Field (Cells.fine o M) → ℂ} {z₀ : ℂ} {P : Cut o M}

open Torus.Bridge
variable {f : Site N → Probe} {S : Finset (Site N)}

variable {C : Channel q.sides M}

variable {cap : Mesh 1 → ℕ} {θ : ℝ}

variable {F₀ G₀ : Field (Cells.fine o M) → ℂ}
variable {J : Comparison.Test N} {g₀ : Comparison.Test M}

variable {P₁ P₂ : Field M → ℂ}

variable {ι : Type} [Fintype ι] {Z₁ : ι → Comparison.Test N} {Z₂ : ι → Comparison.Test M}

def Limited (q : Mesh 1) (k : ℤ) (C : Channel q.sides M) (r : ℕ) (t : ℝ) :=
  ∀ (i : Site M) (ι : Type) [Fintype ι] (Z : ι → Comparison.Test M),
    Outcomes i r Z → ∑ j, ‖unrestricted q k C (Z j)‖ ≤ 1+t

lemma full_limited (o : ℕ+) (h : L ∈ sizes) (cap : Mesh 1 → ℕ) (k : ℤ) (v : 0 < t) :
    ∀ᶠ q in approach thermalNode L, ∀ d ≤ spatialCap o cap q, ∀ M (C : Channel q.sides M),
      March o τ q d C → ∀ r ≤ spatialCap o cap q, Limited q k C r t := by
  filter_upwards [all_variation k h (spatial_limit o cap h) v] with q b d l M C g r a i I _ X z
  obtain ⟨x,Z,y,e⟩ := g.pull_outcomes z k
  simp only [e,inspect_shift (k:=k) x (pulledRadius o d r) Z]
  exact b _ _ (y.boxes (span_bound o l a))

def measuredCap (o : ℕ+) (τ : ℝ) (cap : Mesh 1 → ℕ) :=
  pathCap o τ (spatialCap o cap)

lemma measured_grows (o : ℕ+) (p : 0 < τ) (b : Unlimited cap) :
    Unlimited (measuredCap o τ cap) :=
  path_unlimited o p (b.restrict_cap (volume_often o))

lemma measured_le (o : ℕ+) (τ : ℝ) (cap : Mesh 1 → ℕ) (q : Mesh 1) :
    measuredCap o τ cap q ≤ cap q :=
  (reserve_le (Watched o τ) _ q).trans (reserve_le (FitsVolume o) cap q)

lemma measured_fits (o : ℕ+) (τ : ℝ) (cap : Mesh 1 → ℕ) (q : Mesh 1) :
    actualDepth o τ (measuredCap o τ cap) q ≤ spatialCap o cap q :=
  (actual_le _ _ _ _).trans ((pace_le _ _ _ _).trans (reserve_le _ _ _))

end YMCS.Marked.Shell.LocalPhase
end
