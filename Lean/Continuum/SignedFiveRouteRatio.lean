import SignedFiveRouteGrowth
/-! Ratios of unnormalized accepted masses, with no occurrence of the original partition function. -/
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

def acceptedTotal (q : Mesh 1) (k : ℤ) (C : Channel q.sides M) (F : Field q.sides → ℂ) :=
  ∫ V, C.send (fun U => density (beta 1 q.a) k U * F U) V ∂prior M

lemma weigh_total (C : Channel q.sides M) {F : Field q.sides → ℂ}
    (h : Integrable (fun U => density (beta 1 q.a) k U * F U) (prior _)) :
    weigh (beta 1 q.a) k (finalTest C) F =
      acceptedTotal q k C F / Z q.sides (beta 1 q.a) k := by
  rw [acceptedTotal,integrate_return C h,weigh,Torus.expectation,inspect]
  congr 1
  refine integral_congr_ae (.of_forall fun U => ?_)
  simp only [Complex.real_smul]
  ring

lemma route_ratio (C : Channel q.sides M) {F : Field q.sides → ℂ}
    (h : Integrable (fun U => density (beta 1 q.a) k U * F U) (prior _)) :
    filteredLaw (beta 1 q.a) k (finalTest C) F =
      acceptedTotal q k C F / acceptedTotal q k C (fun _ => 1) := by
  rw [filteredLaw,weighedZ,weigh_total C h,weigh_total C (integ _ _ measurable_const
    (fun _ => norm_one.le))]
  exact div_div_div_cancel_right₀ (grid_nz k q) _ _

theorem route_live (o : ℕ+) (p : 0 < τ) (b : Unlimited cap) (k : ℤ) (h : L ∈ sizes) :
    ∀ᶠ q in approach thermalNode L, acceptedTotal q k (routeFor o p cap q).chain
      (fun _ => 1) ≠ 0 := by
  filter_upwards [(reliable_route o p b k).live h] with q z
  rw [weighedZ,selectRoute,weigh_total _ (integ _ _ measurable_const
    (fun _ => norm_one.le))] at z
  intro v
  rw [v,zero_div,norm_zero] at z
  norm_num at z

theorem growing_criterion (k : ℤ) (p : 0 < τ) (m : 1 < o.val) (a : 0 < θ) (b : θ < 1)
    {g r : ℝ} (hg : 0 < g) (hr : 0 < r) :
    FixedTorusLimit g k r ↔
      SelectedFirst o θ k.natAbs (selectRoute o p (gridDepth o.val θ))
        (selectRoute 1 p (gridDepth o.val θ)) ∧
      SelectedProducts o θ k.natAbs (selectRoute o p (gridDepth o.val θ)) :=
  chosen_limit k (reliable_route o p (grid_unlimited m a) _)
    (reliable_route 1 p (grid_unlimited m a) _) m a b hg hr

end YMCS.Marked.Shell.LocalPhase
end
