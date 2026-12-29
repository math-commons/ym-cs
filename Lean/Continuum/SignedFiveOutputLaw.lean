import SignedFiveOutputNormalize
import SignedFiveOutputBound
/-! Normalize the terminal measurements by their own accepted mass. -/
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

def pathMass (q : Mesh 1) (k : ℤ) (C : Channel q.sides M) :=
  accepted q k C (Comparison.Test.sure M)

def conditionalOut (q : Mesh 1) (k : ℤ) (C : Channel q.sides M) (X : Comparison.Test M) :=
  accepted q k C X / pathMass q k C

lemma March.out_total (h : March o τ q d C) (a : Outcomes i R Z₂) (k : ℤ) :
    ∑ j, accepted q k C (Z₂ j) = pathMass q k C :=
  a.mass (h.unmarked k 0 0).integrable.2

lemma March.normal_out (h : March o τ q d C) (a : Outcomes i R Z₂)
    (y : pathMass q k C ≠ 0) :
    ∑ j, conditionalOut q k C (Z₂ j) = 1 := by
  simp only [conditionalOut,← sum_div,h.out_total a k,div_self y]

lemma MatchesAt.live_out (u : MatchesAt o τ q k R 1 d j) (h : March o τ q d C)
    (x : q.a^(j+1) ≤ 1/2) : 1/2 ≤ ‖pathMass q k C‖ := by
  have a : Outcomes (0:Site M) R (fun _ : Unit => Comparison.Test.sure M) :=
    ⟨fun _ => sensitive_sure _ _,fun _ => by simp [Comparison.Test.sure]⟩
  have e := h.unrestricted_sum a k
  simp only [Fintype.sum_unique] at e
  have z := u.local_read h (sensitive_sure (0:Site M) R)
  rw [e] at z
  exact ratio_half (z.trans x)

end YMCS.Marked.Shell.LocalPhase
end
