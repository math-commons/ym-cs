import SignedFivePathCap
/-! The strengthened construction criterion uses the same paths as the joint measurement estimate. -/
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

def guardedCap (o : ℕ+) (τ θ : ℝ) := pathCap o τ (gridDepth o.val θ)

lemma guarded_grows (p : 0 < τ) (m : 1 < o.val) (a : 0 < θ) :
    Unlimited (guardedCap o τ θ) := path_unlimited o p (grid_unlimited m a)

lemma guarded_fine (τ : ℝ) (m : 1 < o.val) (a : 0 < θ) (b : θ < 1) :
    FineCap o (guardedCap o τ θ) :=
  (natural_cap m a.le b).shrink (reserve_le _ _)

lemma guarded_le (o : ℕ+) (τ θ : ℝ) (q : Mesh 1) :
    guardedCap o τ θ q ≤ gridDepth o.val θ q := reserve_le _ _ _

theorem path_criterion (k : ℤ) (p : 0 < τ) (m : 1 < o.val) (a : 0 < θ) (b : θ < 1)
    {g r : ℝ} (hg : 0 < g) (hr : 0 < r) :
    FixedTorusLimit g k r ↔
      SelectedFirst o θ k.natAbs (selectRoute o p (guardedCap o τ θ))
        (selectRoute 1 p (pathCap 1 τ (gridDepth o.val θ))) ∧
      SelectedProducts o θ k.natAbs (selectRoute o p (guardedCap o τ θ)) :=
  chosen_limit k (reliable_route o p (guarded_grows p m a) _)
    (reliable_route 1 p (path_unlimited 1 p (grid_unlimited m a)) _) m a b hg hr

end YMCS.Marked.Shell.LocalPhase
end
