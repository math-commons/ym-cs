import SignedFiveEventsTV
import SignedFiveOutcomes
/-! A dimension-independent comparison for finite observations after any accepted prefix. -/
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

lemma MatchesAt.outcomes (u : MatchesAt o τ q k R 1 d j) (h : March o τ q d C)
    (a : Outcomes i R Z₂) :
    ∑ z, ‖unrestricted q k C (Z₂ z) - accepted q k C (Z₂ z)‖ ≤ 4*q.a^(j+1) := by
  apply complex_events
  intro S
  have e := (h.unmarked k 0 0).integrable
  simp only [unrestricted,accepted,sum_sub_distrib,← a.read S e.1,← a.read S e.2]
  exact u.local_read h (a.sensitive S)

theorem terminal_tv (o : ℕ+) (p : 0 < τ) (h : L ∈ sizes) (b : Unlimited cap)
    (k : ℤ) (R j : ℕ) :
    ∀ᶠ q in approach thermalNode L, ∀ d ≤ actualDepth o τ (pathCap o τ cap) q, ∀ M
      (C : Channel q.sides M), March o τ q d C → ∀ (i : Site M)
      (ι : Type) [Fintype ι] (Z₂ : ι → Comparison.Test M), Outcomes i R Z₂ →
        ∑ z, ‖unrestricted q k C (Z₂ z) - accepted q k C (Z₂ z)‖ ≤ q.a^(j+1) := by
  filter_upwards [watched_route o p h b k R 1 (j+1),spare_power L 4 j]
    with q e t₀ d y M C v i I _ Z a
  exact ((e d y).outcomes v a).trans t₀

end YMCS.Marked.Shell.LocalPhase
end
