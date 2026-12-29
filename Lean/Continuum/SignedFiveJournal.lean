import SignedFiveMirrorAdd
import SignedFiveMirrorGrid
import SignedFiveMirrorStep
/-! Paired signed histories with measurements at every layer including the initial grid. -/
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

inductive Journal (o : ℕ+) (τ : ℝ) (q : Mesh 1) (k : ℤ) (R m : ℕ) :
    ℕ → {M : Shape} → Channel q.sides M → (Field M → ℂ) → (Field M → ℂ) → Prop where
  | initial {H : Comparison.Test q.sides} (a : Sensors R m H) :
      Journal o τ q k R m 0 .stay (markedBy (bareInput q k) H) (markedBy (bareInput q k) H)
  | record {d : ℕ} {M : Shape} {C : Channel q.sides (Cells.fine o M)}
      {F G : Field (Cells.fine o M) → ℂ} {H : Comparison.Test M}
      (h : Journal o τ q k R m d C F G) (p : 0 ≤ stageB o q (d+1)/τ)
      (a : Sensors R m H) :
      Journal o τ q k R m (d+1) (.step C (coreCut o M (stageB o q (d+1))) p)
        (markedBy ((Cut.whole o M).applyK (stageB o q (d+1)/τ) F) H)
        (markedBy ((coreCut o M (stageB o q (d+1))).applyK (stageB o q (d+1)/τ) G) H)

variable {P₁ P₂ : Field M → ℂ}

lemma Journal.march (h : Journal o τ q k R m d C P₁ P₂) : March o τ q d C := by
  induction h with
  | initial _ => exact .start
  | record _ p _ ih => exact ih.next p

lemma Journal.integrable (h : Journal o τ q k R m d C P₁ P₂) :
    Integrable P₁ (prior M) ∧ Integrable P₂ (prior M) := by
  induction h with
  | initial _ => exact ⟨mark_int (bare_int _ _) _,mark_int (bare_int _ _) _⟩
  | record _ p _ ih =>
    exact ⟨mark_int (Cut.int_apply _ p ih.1) _,mark_int (Cut.int_apply _ p ih.2) _⟩

end YMCS.Marked.Shell.LocalPhase
end
