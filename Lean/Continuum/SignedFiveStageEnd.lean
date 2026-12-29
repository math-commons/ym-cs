import SignedFiveStageSupport
/-! The final coarse measurement on any fixed flat tube is eventually exact. -/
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

variable {ι : Type*} {G₀ : Filter ι} {Q : ι → Mesh 1}

lemma FineCap.small (a : FineCap o cap) (τ : ℝ) (L : Period) :
    Tendsto (fun q => MarkFlow.radius (stageB o q (actualDepth o τ cap q)))
      (approach thermalNode L) (𝓝 0) :=
  MarkFlow.radius_zero.comp (a.high τ L)

theorem terminal_read (a : FineCap o cap) (p : 0 < τ) (b : 0 < t)
    (h : Tendsto Q G₀ (approach thermalNode L))
    (g : Tendsto (fun i => actualDepth o τ cap (Q i)) G₀ atTop) (k : ℤ) :
    ∀ᶠ i in G₀, ∀ F : Field (Q i).sides → ℂ,
      acceptedTotal (Q i) k (routeFor o p cap (Q i)).chain F =
      capture (routeFor o p cap (Q i)).chain t
        (fun U => density (beta 1 (Q i).a) k U * F U) := by
  filter_upwards [g.eventually (eventually_gt_atTop 0),
    h.eventually ((a.small τ L).eventually (gt_mem_nhds b))] with i v u F
  exact ((routeFor o p cap (Q i)).valid.capture v u.le _).symm

theorem terminal_sides (a : FineCap o cap) (p : 0 < τ) (h : L ∈ sizes) (i : Axis) :
    Tendsto (fun q => ((routeFor o p cap q).output i).val) (approach thermalNode L) atTop := by
  have v : Tendsto thermalNode (approach (thermalNode (R:=1)) L) (𝓝 (0,L)) := tendsto_comap
  have u := tendsto_pi_nhds.mp v.snd_nhds i
  refine tendsto_atTop.2 fun j => ?_
  have z := (a.limit τ L).mul_const (j:ℝ)
  rw [zero_mul] at z
  filter_upwards [z.eventually_lt u (h i)] with q d
  have e := (routeFor o p cap q).valid.extent i
  change stageSpacing o q _ * (j:ℝ) < lengths q i at d
  rw [← e] at d
  exact Nat.cast_le.mp (le_of_mul_le_mul_left d.le (stage_pos _ _ _))

end YMCS.Marked.Shell.LocalPhase
end
