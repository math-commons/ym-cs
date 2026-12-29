import SignedFiveJournalError
/-! A cap may be reduced for additional measurements while preserving the construction criterion. -/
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

def Recurring (B : Mesh 1 → ℕ → Prop) :=
  ∀ L ∈ sizes, ∀ d : ℕ, ∀ᶠ q in approach thermalNode L, B q d

def reserve (B : Mesh 1 → ℕ → Prop) (cap : Mesh 1 → ℕ) (q : Mesh 1) :=
  Nat.findGreatest (B q) (cap q)

lemma reserve_le (B : Mesh 1 → ℕ → Prop) (cap : Mesh 1 → ℕ) (q : Mesh 1) :
    reserve B cap q ≤ cap q := Nat.findGreatest_le _

lemma Unlimited.restrict_cap {B : Mesh 1 → ℕ → Prop} (b : Unlimited cap) (a : Recurring B) :
    Unlimited (reserve B cap) := by
  intro L h
  refine tendsto_atTop.2 fun d => ?_
  filter_upwards [a L h d,(b L h).eventually (eventually_ge_atTop d)] with q x y
  exact Nat.le_findGreatest y x

lemma Recurring.ready {B : Mesh 1 → ℕ → Prop} (a : Recurring B) (h : L ∈ sizes)
    (cap : Mesh 1 → ℕ) : ∀ᶠ q in approach thermalNode L, B q (reserve B cap q) := by
  filter_upwards [a L h 0] with q x
  exact Nat.findGreatest_spec (Nat.zero_le _) x

lemma FineCap.shrink (h : FineCap o cap) {u : Mesh 1 → ℕ} (a : ∀ q, u q ≤ cap q) :
    FineCap o u := fun L => squeeze_zero (fun q => (stage_pos o q _).le)
      (fun q => stage_finer o q (a q)) (h L)

lemma depth_under (o : ℕ+) (τ : ℝ) (b : Unlimited cap) (p : 0 < τ)
    (h : L ∈ sizes) {ι : Type*} {f : Filter ι} {Q : ι → Mesh 1}
    (x : Tendsto Q f (approach thermalNode L))
    (y : ∀ᶠ i in f, HasBlocks o (Q i) (cap (Q i))) :
    Tendsto (fun i => actualDepth o τ cap (Q i)) f atTop := by
  apply ((pace_grows o p h (b L h)).comp x).congr'
  exact y.mono fun _ e => (actual_eq τ e).symm

end YMCS.Marked.Shell.LocalPhase
end
