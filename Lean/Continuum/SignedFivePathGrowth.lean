import SignedFivePathCriterion
/-! Divergence on the prescribed filters for every admissible refinement of the cap. -/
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

lemma first_cap (p : 0 < τ) (b : Unlimited cap) (u : ∀ q, cap q ≤ gridDepth o.val θ q)
    (h : L ∈ sizes) :
    Tendsto (actualDepth o τ cap) (aligned o θ L) atTop := by
  have d : ∀ᶠ q in aligned o θ L, Divisible o θ q :=
    tendsto_principal.mp (tendsto_id.mono_left (show aligned o θ L ≤
      Filter.principal {q | Divisible o θ q} from inf_le_right))
  have w : Tendsto id (aligned o θ L) (approach (thermalNode (R := 1)) L) :=
    tendsto_id.mono_left inf_le_left
  exact depth_under o τ b p h w (d.mono (fun q e => blocks_earlier e (u q)))

lemma products_cap (p : 0 < τ) (b : Unlimited cap) (u : ∀ q, cap q ≤ gridDepth o.val θ q)
    {X : Samples n} (h : X.1 ∈ sizes) :
    Tendsto (fun x => actualDepth o τ cap x.grid)
      (strideNode (blockPower o.val θ) univ X) atTop := by
  let G := strideNode (blockPower o.val θ) univ X
  have x := (grid_tends X).mono_left (stride_le (blockPower o.val θ) univ X)
  apply depth_under o τ b p h x
  filter_upwards [on_stride (tendsto_id :
    Tendsto id G (strideNode (blockPower o.val θ) univ X))] with z e
  exact blocks_earlier (fun i => e i (mem_univ i)) (u z.grid)

theorem watched_route (o : ℕ+) (p : 0 < τ) (h : L ∈ sizes) (b : Unlimited cap)
    (k : ℤ) (R m j : ℕ) :
    ∀ᶠ q in approach thermalNode L, ∀ d ≤ actualDepth o τ (pathCap o τ cap) q,
      MatchesAt o τ q k R m d j := by
  filter_upwards [watched_until o p h b k R m j] with q e d a
  exact e d (a.trans ((actual_le _ _ _ _).trans (pace_le _ _ _ _)))

end YMCS.Marked.Shell.LocalPhase
end
