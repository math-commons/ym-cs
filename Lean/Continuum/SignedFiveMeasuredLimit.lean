import SignedFiveOutputProb
/-! The terminal probability comparison and the fixed-torus criterion use the same depths. -/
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

theorem measured_criterion (k : ℤ) (p : 0 < τ) (m : 1 < o.val) (a : 0 < θ) (b : θ < 1)
    {g r : ℝ} (hg : 0 < g) (hr : 0 < r) :
    FixedTorusLimit g k r ↔
      SelectedFirst o θ k.natAbs (selectRoute o p (measuredCap o τ (gridDepth o.val θ)))
        (selectRoute 1 p (measuredCap 1 τ (gridDepth o.val θ))) ∧
      SelectedProducts o θ k.natAbs (selectRoute o p (measuredCap o τ (gridDepth o.val θ))) :=
  chosen_limit k (reliable_route o p (measured_grows o p (grid_unlimited m a)) _)
    (reliable_route 1 p (measured_grows 1 p (grid_unlimited m a)) _) m a b hg hr

theorem measured_depths (p : 0 < τ) (m : 1 < o.val) (a : 0 < θ) (b : θ < 1)
    (h : L ∈ sizes) :
    let f := measuredCap o τ (gridDepth o.val θ)
    FineCap o f ∧ Tendsto (actualDepth o τ f) (aligned o θ L) atTop ∧
    (∀ n : ℕ, ∀ X ∈ separated n, Tendsto (fun x => actualDepth o τ f x.grid)
      (strideNode (blockPower o.val θ) univ X) atTop) ∧
    Tendsto (fun q => actualDepth 1 τ (measuredCap 1 τ (gridDepth o.val θ)) (refGrid q))
      (approach thermalNode L) atTop :=
  ⟨(natural_cap m a.le b).shrink (measured_le _ _ _),
    first_cap p (measured_grows o p (grid_unlimited m a)) (measured_le _ _ _) h,
    fun _ _ e => products_cap p (measured_grows o p (grid_unlimited m a))
      (measured_le _ _ _) e.1,depth_reference (measured_grows 1 p (grid_unlimited m a)) p L⟩

end YMCS.Marked.Shell.LocalPhase
end
