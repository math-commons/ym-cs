import SignedFiveTrueMass
/-! Exterior integral and stability of the normalization after restriction. -/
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

theorem torus_exterior (k : ℤ) (h : L ∈ sizes) (p : 0 < l) (y : 0 < c) (j : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L,
      ∀ t : ℝ, c*MarkFlow.radius (beta 1 q.a/l) ≤ t →
      ‖signedEvent (exterior q.sides t) (density (beta 1 q.a) k) /
        Z q.sides (beta 1 q.a) k‖ ≤ q.a^(j+1) := by
  filter_upwards [global_mass k h p y j] with q m t a
  rw [← signed_last _ (density_integrable _ _),sub_div]
  change ‖Z q.sides (beta 1 q.a) k / _ - coreZ q k t / _‖ ≤ _
  rw [div_self (grid_nz k q)]
  exact m t a

lemma ratio_half {z : ℂ} (a : ‖1-z‖ ≤ 1/2) : 1/2 ≤ ‖z‖ := by
  have v := norm_sub_norm_le (1:ℂ) z
  rw [norm_one] at v
  linarith

theorem safe_core (k : ℤ) (h : L ∈ sizes) (p : 0 < l) (y : 0 < c) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L,
      ∀ t : ℝ, c*MarkFlow.radius (beta 1 q.a/l) ≤ t →
        coreZ q k t ≠ 0 ∧ 1/2 ≤ ‖coreZ q k t / Z q.sides (beta 1 q.a) k‖ := by
  filter_upwards [global_mass k h p y 0,
    (spacing L).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with q m a t v
  have b := ratio_half ((m t v).trans (by simpa using a.le))
  refine ⟨fun e => ?_,b⟩
  rw [e,zero_div,norm_zero] at b
  norm_num at b

end YMCS.Marked.Shell.LocalPhase
end
