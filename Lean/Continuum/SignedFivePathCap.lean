import SignedFiveReserve
/-! Require all bounded local measurements through every earlier layer at once. -/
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

def Watched (o : ℕ+) (τ : ℝ) (q : Mesh 1) (d : ℕ) :=
  ∀ k ∈ Finset.Icc (-(d:ℤ)) d, ∀ R ∈ range (d+1), ∀ m ∈ range (d+1),
    ∀ j ∈ range (d+1), ∀ i ∈ range (d+1), MatchesAt o τ q k R m i j

lemma watched_often (o : ℕ+) (p : 0 < τ) : Recurring (Watched o τ) := by
  intro L h d
  exact (eventually_all_finset _).mpr fun k _ => (eventually_all_finset _).mpr fun R _ =>
    (eventually_all_finset _).mpr fun m _ => (eventually_all_finset _).mpr fun j _ =>
      (eventually_all_finset _).mpr fun i _ => journal_error k h o p R m i j

def pathCap (o : ℕ+) (τ : ℝ) (cap : Mesh 1 → ℕ) := reserve (Watched o τ) cap

lemma path_unlimited (o : ℕ+) (p : 0 < τ) (b : Unlimited cap) :
    Unlimited (pathCap o τ cap) := b.restrict_cap (watched_often o p)

theorem watched_until (o : ℕ+) (p : 0 < τ) (h : L ∈ sizes) (b : Unlimited cap)
    (k : ℤ) (R m j : ℕ) :
    ∀ᶠ q in approach thermalNode L, ∀ d ≤ pathCap o τ cap q, MatchesAt o τ q k R m d j := by
  have a := path_unlimited o p b L h
  have c₀ : ∀ᶠ q in approach thermalNode L, Watched o τ q (pathCap o τ cap q) :=
    (watched_often o p).ready h cap
  filter_upwards [c₀,a.eventually (eventually_ge_atTop k.natAbs),a.eventually (eventually_ge_atTop R),
    a.eventually (eventually_ge_atTop m),a.eventually (eventually_ge_atTop j)] with q e u x y z i f
  exact e k (mem_Icc.mpr (by omega)) R (mem_range.mpr (by omega)) m (mem_range.mpr (by omega))
    j (mem_range.mpr (by omega)) i (mem_range.mpr (by omega))

end YMCS.Marked.Shell.LocalPhase
end
