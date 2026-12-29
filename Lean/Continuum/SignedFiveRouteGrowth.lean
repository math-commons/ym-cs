import SignedFiveRouteChoice
/-! The implemented depth diverges on both filters, and on every reference mesh approach. -/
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

lemma grid_unlimited (a : 1 < o.val) (p : 0 < θ) : Unlimited (gridDepth o.val θ) :=
  fun L _ => depth_grows a p L

lemma depth_first (a : 1 < o.val) (p : 0 < θ) (v : 0 < τ) (h : L ∈ sizes) :
    Tendsto (actualDepth o τ (gridDepth o.val θ)) (aligned o θ L) atTop := by
  have d : ∀ᶠ q in aligned o θ L, Divisible o θ q :=
    tendsto_principal.mp (tendsto_id.mono_left (show aligned o θ L ≤
      Filter.principal {q | Divisible o θ q} from inf_le_right))
  have w : aligned o θ L ≤ approach (thermalNode (R := 1)) L := inf_le_left
  apply ((pace_grows o v h (depth_grows a p L)).mono_left w).congr'
  exact d.mono fun _ e => (actual_eq τ (cap:=gridDepth o.val θ) e).symm

lemma depth_products (a : 1 < o.val) (p : 0 < θ) (v : 0 < τ) {X : Samples n}
    (h : X.1 ∈ sizes) :
    Tendsto (fun u => actualDepth o τ (gridDepth o.val θ) u.grid)
      (strideNode (blockPower o.val θ) univ X) atTop := by
  let G := strideNode (blockPower o.val θ) univ X
  have x := (grid_tends X).mono_left (stride_le (blockPower o.val θ) univ X)
  apply ((pace_grows o v h (depth_grows a p X.1)).comp x).congr'
  filter_upwards [on_stride (tendsto_id :
    Tendsto id G (strideNode (blockPower o.val θ) univ X))] with u e
  exact (actual_eq τ (o:=o) (q:=u.grid) (cap:=gridDepth o.val θ) (fun i => e i (mem_univ i))).symm

lemma depth_reference (b : Unlimited cap) (v : 0 < τ) (L : Period) :
    Tendsto (fun q => actualDepth 1 τ cap (refGrid q)) (approach thermalNode L) atTop := by
  have e : (fun _ => (1:ℝ)) ∈ sizes := fun _ => zero_lt_one
  apply ((pace_grows 1 v e (b _ e)).comp (ref_grid_limit L)).congr
  intro q
  exact (actual_eq τ (o:=1) (q:=refGrid q) (cap:=cap) (fun i => by simp)).symm

end YMCS.Marked.Shell.LocalPhase
end
