import SignedFiveOutputLaw
/-! Normalize the accepted field independently at each prefix of a growing history. -/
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

variable {ι : Type} [Fintype ι] {Z₁ : ι → Comparison.Test N} {Z₂ : ι → Comparison.Test M}

def ReadsClose (q : Mesh 1) (k : ℤ) (C : Channel q.sides M) (R j : ℕ) :=
  1/2 ≤ ‖pathMass q k C‖ ∧ ∀ (i : Site M) (ι : Type) [Fintype ι]
    (Z : ι → Comparison.Test M), Outcomes i R Z →
    ∑ z, ‖unrestricted q k C (Z z) - conditionalOut q k C (Z z)‖ ≤ q.a^(j+1)

theorem output_tv (o : ℕ+) (p : 0 < τ) (h : L ∈ sizes) (b : Unlimited cap)
    (k : ℤ) (R j : ℕ) :
    ∀ᶠ q in approach thermalNode L, ∀ d ≤ actualDepth o τ (measuredCap o τ cap) q,
      ∀ M (C : Channel q.sides M), March o τ q d C → ReadsClose q k C R j := by
  have g : Unlimited (spatialCap o cap) := b.restrict_cap (volume_often o)
  filter_upwards [watched_route o p h g k R 1 0,terminal_tv o p h g k R (j+1),
    full_limited (τ:=τ) o h cap k zero_lt_one,(g L h).eventually (eventually_ge_atTop R),
    spare_power L 6 j,(spacing L).eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))]
    with q u e a l f v d w M C h₀
  have x : q.a^(0+1) ≤ 1/2 := by simpa using v.le
  refine ⟨(u d w).live_out h₀ x,fun i I _ Z z => ?_⟩
  have y := a d (w.trans (measured_fits _ _ _ _)) M C h₀ R l i I Z z
  have m₀ : q.a^(j+1+1) ≤ 1/2 :=
    (pow_le_pow_of_le_one q.pos.le (by linarith) (by omega : 0+1 ≤ j+1+1)).trans x
  exact (outcome_norm (h₀.unrestricted_sum z k) (h₀.out_total z k) (e d w M C h₀ i I Z z)
    m₀ (y.trans_eq (by norm_num))).trans f

end YMCS.Marked.Shell.LocalPhase
end
