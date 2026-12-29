import SignedFivePace
/-! Choose the largest feasible prefix under a common bound on depth. -/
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

def Unlimited (cap : Mesh 1 → ℕ) :=
  ∀ L ∈ sizes, Tendsto cap (approach thermalNode L) atTop

theorem prefix_control (o : ℕ+) (p : 0 < τ) (h : L ∈ sizes) (b : Unlimited cap)
    (k : ℤ) (n j : ℕ) :
    ∀ᶠ q in approach thermalNode L, ∀ i ≤ pace o τ cap q, ∀ (M : Shape) (C : Channel q.sides M),
      March o τ q i C → Retains k q (finalTest C) n j := by
  have a := pace_grows o p h (b L h)
  filter_upwards [pace_ok o p h cap,a.eventually (eventually_ge_atTop k.natAbs),
    a.eventually (eventually_ge_atTop n),a.eventually (eventually_ge_atTop j)] with q e u y z i f
  exact e k (mem_Icc.mpr (by omega)) n (mem_range.mpr (by omega)) j (mem_range.mpr (by omega))
    i (mem_range.mpr (by omega))

def actualDepth (o : ℕ+) (τ : ℝ) (cap : Mesh 1 → ℕ) (q : Mesh 1) :=
  Nat.findGreatest (HasBlocks o q) (pace o τ cap q)

lemma actual_le (o : ℕ+) (τ : ℝ) (cap : Mesh 1 → ℕ) (q : Mesh 1) :
    actualDepth o τ cap q ≤ pace o τ cap q := Nat.findGreatest_le _

lemma actual_fits (o : ℕ+) (τ : ℝ) (cap : Mesh 1 → ℕ) (q : Mesh 1) :
    HasBlocks o q (actualDepth o τ cap q) :=
  Nat.findGreatest_spec (Nat.zero_le _) (fun i => by simp)

lemma actual_eq (τ : ℝ) (a : HasBlocks o q (cap q)) :
    actualDepth o τ cap q = pace o τ cap q :=
  Nat.findGreatest_eq (blocks_earlier a (pace_le _ _ _ _))

end YMCS.Marked.Shell.LocalPhase
end
