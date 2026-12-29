import SignedFivePatchLaw
/-! Simultaneous bounds over all choices of original sites and tests. -/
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
variable {ι : Type}  {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

variable {S : Finset (Site N)} {u₁ : Site N → Probe}

open MarkFlow
variable {δ : ℝ}

open Torus.Vacuum.Forest

variable {R E A B : Finset (Site N)}

theorem patch_ready (k : ℤ) (h : L ∈ sizes) (p : 0 < l) (y : 0 < c)
    (e : 0 < w) (f : 0 < m) (j : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, PatchLaw q k w m j l c := by
  let J := 4+(j+1)
  obtain ⟨δ,a,b⟩ := enough_slots h (show 0 < w*2 by positivity)
  filter_upwards [b,funded_eventually k h,funded_eventually 0 h,affordable k h,
    affordable 0 h,patch_echoes k h p y (show 0 < w*(J+1+3) by positivity) f (J+1+1),
    patch_echoes 0 h p y (show 0 < w*(2*(J+1)+1+3) by positivity) f (2*(J+1)+1+1),
    debt_paid k h a,site_rate L,blocks_grow L a (j+1),
    (spacing L).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))]
    with q d z z₀ d₀ r r₀ u₀ t₀ s s₀ v
  exact patch_law (combine_patch z d₀ r₀ e d) (combine_patch z₀ r u₀ e d) t₀ v.le s e s₀

end YMCS.Marked.Shell.LocalPhase
end
