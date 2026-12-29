import SignedFiveJournalLaw
/-! All-power comparison of complete path readings on the original signed normalization. -/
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

def MatchesAt (o : ℕ+) (τ : ℝ) (q : Mesh 1) (k : ℤ) (R m d j : ℕ) :=
  ∀ (M : Shape) (C : Channel q.sides M) (F G : Field M → ℂ), Journal o τ q k R m d C F G →
    ‖(∫ U, F U ∂prior M) - ∫ U, G U ∂prior M‖ ≤ q.a^(j+1)

theorem journal_error (k : ℤ) (h : L ∈ sizes) (o : ℕ+) (p : 0 < τ) (R m d j : ℕ) :
    ∀ᶠ q in approach thermalNode L, MatchesAt o τ q k R m d j := by
  obtain ⟨_,e⟩ := journal_law k h o p m d (r:=R+1) (by omega)
    (Nat.le_succ R) (show (0:ℝ)<1/4 by norm_num) le_rfl j 0
  filter_upwards [e] with q a M C F G v
  exact (a _ _ _ _ v).error

lemma sure_mark (F : Field N → ℂ) : markedBy F (Comparison.Test.sure N) = F := by
  funext U
  exact one_smul ℝ _

lemma journal_base (h : March o τ q d C) {H : Comparison.Test q.sides} (a : Sensors R m H)
    (k : ℤ) : Journal o τ q k R m d C
      (C.full (initDensity q k (reader H))) (C.send (initDensity q k (reader H))) := by
  rw [← marked_initial]
  induction h with
  | start => exact .initial a
  | next _ p ih =>
    have b := ih.record p (sense_unit _ _ _)
    rw [sure_mark,sure_mark] at b
    exact b

end YMCS.Marked.Shell.LocalPhase
end
