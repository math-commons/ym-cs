import SignedFiveSampleLimit
import SignedFiveReadCurve
/-! Sampling restricts the spacing alone and retains all choices at nearest-count ties. -/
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


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {ε w : ℝ} {X : Samples n}

variable {ι : Type} {G₁ : Filter ι} {Q : ι → Mesh 1} {u₁ : ι → ℝ}

def sampledAt (G₁ : Filter ι) (Q : ι → Mesh 1) :=
  G₁ ⊓ Filter.principal {i | SampledGrid (Q i)}

lemma sampled_le (G₁ : Filter ι) (Q : ι → Mesh 1) : sampledAt G₁ Q ≤ G₁ := inf_le_left

lemma sampled_bound {f : ι → ℂ} {z : ℂ} (a : Tendsto f (sampledAt G₁ Q) (𝓝 z))
    (v : 0 < ε) : ∀ᶠ i in G₁, SampledGrid (Q i) → ‖f i-z‖ ≤ ε := by
  have h := Metric.tendsto_nhds.mp a ε v
  rw [sampledAt,eventually_inf_principal] at h
  exact h.mono fun i e u => by simpa only [dist_eq_norm] using (e u).le

lemma sampled_diag {z : ℂ} (a : Tendsto (oneDiag k 0)
    (sampledAt (approach thermalNode L) id) (𝓝 z)) :
    SampleLimit (approach thermalNode L) id (diagCurve k) z := by
  intro ε v
  filter_upwards [all_mesh (sampled_bound a v)] with q t b e g
  have y := t b e (re_sampled e g)
  rw [diag_read,re_beta] at y
  exact y

lemma sampled_words {z : ℂ} {p : Fin n → Label} (a : Tendsto (localRead k p)
    (sampledAt (approach fieldNode X) Observation.grid) (𝓝 z)) :
    SampleLimit (approach fieldNode X) Observation.grid (wordCurve k p) z := by
  intro ε v
  filter_upwards [all_obs (sampled_bound a v)] with o t b e g
  have y := t b e (re_sampled e g)
  rw [curve_read,show (replaceGrid o b e).grid = regrid o.grid b e from rfl,re_beta] at y
  exact y

end YMCS.Marked.Shell.LocalPhase
end
