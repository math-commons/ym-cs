import SignedFiveAnyField
/-! The global exclusion estimate for the true signed density and the original partition function. -/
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

def coreZ (q : Mesh 1) (k : ℤ) (t : ℝ) :=
  ∫ U in Laws.flatSet q.sides t, density (beta 1 q.a) k U ∂prior q.sides

lemma gate_integral (q : Mesh 1) (k : ℤ) (b : 0 ≤ t) :
    manyAt q k (allSignals q.sides t) ∅ univ =
      coreZ q k t / Z q.sides (beta 1 q.a) k := by
  rw [manyAt,sieveLaw,tally,coreZ,← integral_indicator (Laws.visible _ _)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  by_cases e : flat t U <;> simp [at_all_faces U b,Laws.flatSet,e]

theorem global_mass (k : ℤ) (h : L ∈ sizes) (p : 0 < l) (y : 0 < c) (j : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L,
      ∀ t : ℝ, c*MarkFlow.radius (beta 1 q.a/l) ≤ t →
        ‖1 - coreZ q k t / Z q.sides (beta 1 q.a) k‖ ≤ q.a^(j+1) := by
  filter_upwards [full_site k h p y (show 0 < 2 by decide) j] with q z t a
  have b := (mul_nonneg y.le (MarkFlow.radius_nn (div_pos (beta_pos q) p))).trans a
  rw [← gate_integral _ _ b]
  exact z _ _ a (fun _ => any_signal t) _

end YMCS.Marked.Shell.LocalPhase
end
