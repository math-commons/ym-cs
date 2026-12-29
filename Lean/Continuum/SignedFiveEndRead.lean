import SignedFivePathGrowth
/-! Specialize the path estimate to local measurements of the last field alone. -/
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

lemma March.unmarked (h : March o τ q d C) (k : ℤ) (R m : ℕ) :
    Journal o τ q k R m d C (C.full (bareInput q k)) (C.send (bareInput q k)) := by
  have g := journal_base h (sense_unit _ R m) k
  rw [← marked_initial,sure_mark] at g
  exact g

lemma March.last (h : March o τ q d C) (k : ℤ) (a : Sensors R m g) :
    Journal o τ q k R m d C (markedBy (C.full (bareInput q k)) g)
      (markedBy (C.send (bareInput q k)) g) := by
  cases h with
  | start => exact .initial a
  | next h p => exact (h.unmarked k R m).record p a

def unrestricted (q : Mesh 1) (k : ℤ) (C : Channel q.sides M) (g : Comparison.Test M) :=
  inspect (C.full (bareInput q k)) g

def accepted (q : Mesh 1) (k : ℤ) (C : Channel q.sides M) (g : Comparison.Test M) :=
  inspect (C.send (bareInput q k)) g

lemma MatchesAt.local_read (u : MatchesAt o τ q k R 1 d j) (h : March o τ q d C)
    (a : Sensitive i R g) :
    ‖unrestricted q k C g - accepted q k C g‖ ≤ q.a^(j+1) :=
  u _ _ _ _ (h.last k a.single)

theorem end_error (o : ℕ+) (p : 0 < τ) (h : L ∈ sizes) (b : Unlimited cap)
    (k : ℤ) (R j : ℕ) :
    ∀ᶠ q in approach thermalNode L, ∀ d ≤ actualDepth o τ (pathCap o τ cap) q, ∀ M
      (C : Channel q.sides M), March o τ q d C → ∀ (i : Site M) (g : Comparison.Test M),
        Sensitive i R g → ‖unrestricted q k C g - accepted q k C g‖ ≤ q.a^(j+1) := by
  filter_upwards [watched_route o p h b k R 1 j] with q e d y M C v i g a
  exact (e d y).local_read v a

end YMCS.Marked.Shell.LocalPhase
end
