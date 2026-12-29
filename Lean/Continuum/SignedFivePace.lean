import SignedFiveMarchShape
/-! A common growing depth for all histories, every fixed level, order and precision. -/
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

def CertifiedDepth (o : ℕ+) (τ : ℝ) (q : Mesh 1) (d : ℕ) :=
  ∀ k ∈ Finset.Icc (-(d:ℤ)) d, ∀ n ∈ range (d+1), ∀ j ∈ range (d+1),
    ∀ i ∈ range (d+1), ∀ (M : Shape) (C : Channel q.sides M), March o τ q i C →
      Retains k q (finalTest C) n j

lemma certified_fixed (o : ℕ+) (p : 0 < τ) (h : L ∈ sizes) (d : ℕ) :
    ∀ᶠ q in approach thermalNode L, CertifiedDepth o τ q d :=
  (eventually_all_finset _).mpr fun k _ => (eventually_all_finset _).mpr fun n _ =>
    (eventually_all_finset _).mpr fun j _ => (eventually_all_finset _).mpr fun i _ =>
      march_retains k h o p n i j

def pace (o : ℕ+) (τ : ℝ) (cap : Mesh 1 → ℕ) (q : Mesh 1) :=
  Nat.findGreatest (CertifiedDepth o τ q) (cap q)

lemma pace_le (o : ℕ+) (τ : ℝ) (cap : Mesh 1 → ℕ) (q : Mesh 1) :
    pace o τ cap q ≤ cap q := Nat.findGreatest_le _

lemma pace_grows (o : ℕ+) (p : 0 < τ) (h : L ∈ sizes)
    (b : Tendsto cap (approach thermalNode L) atTop) :
    Tendsto (pace o τ cap) (approach thermalNode L) atTop := by
  refine tendsto_atTop.2 fun d => ?_
  filter_upwards [certified_fixed o p h d,b.eventually (eventually_ge_atTop d)]
    with q a g
  exact Nat.le_findGreatest g a

lemma pace_ok (o : ℕ+) (p : 0 < τ) (h : L ∈ sizes) (cap : Mesh 1 → ℕ) :
    ∀ᶠ q in approach thermalNode L, CertifiedDepth o τ q (pace o τ cap q) := by
  filter_upwards [certified_fixed o p h 0] with q a
  exact Nat.findGreatest_spec (Nat.zero_le _) a

end YMCS.Marked.Shell.LocalPhase
end
