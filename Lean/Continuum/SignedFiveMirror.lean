import SignedFiveStageEnd
/-! Compare a full and an accepted path in the presence of local output marks. -/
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

def markedBy (F : Field N → ℂ) (H : Comparison.Test N) := fun U => H.w U • F U

lemma inspect_mark (F : Field N → ℂ) (X H : Comparison.Test N) :
    inspect (markedBy F X) H = inspect F (pairTest H X) := by
  simp only [inspect,markedBy,pairTest,mul_smul]

lemma mark_int (h : Integrable F (prior N)) (X : Comparison.Test N) :
    Integrable (markedBy F X) (prior N) :=
  h.bdd_smul 1 X.meas.aestronglyMeasurable (.of_forall X.bdd)

lemma inspect_eq (F : Field N → ℂ) {X H : Comparison.Test N} (v : ∀ U, X.w U = H.w U) :
    inspect F X = inspect F H := by
  simp only [inspect,v]

def Mirror (q : Mesh 1) (r : ℕ) (t : ℝ) (w n j : ℕ) (F G : Field N → ℂ) :=
  ∀ (S : Finset (Site N)) (Y : Site N → Comparison.Test N),
    S.card ≤ n → (∀ x, Sensitive x r (Y x)) →
      Shield q r t w j (markedBy G (hit Y S)) (inspect F (hit Y S))

lemma Mirror.read (b : Mirror q r t w n j F G) (a : S.card ≤ n)
    (u : ∀ x, Sensitive x r (Y x)) :
    ‖inspect F (hit Y S) - inspect G (hit Y S)‖ ≤ q.a^(j+1) := (b S Y a u).done

lemma sensitive_sure (x : Site N) (r : ℕ) : Sensitive x r (Comparison.Test.sure N) :=
  fun _ _ _ => rfl

lemma Mirror.error (b : Mirror q r t w n j F G) :
    ‖(∫ U, F U ∂prior N) - ∫ U, G U ∂prior N‖ ≤ q.a^(j+1) := by
  simpa only [inspect,hit,prod_empty,one_smul] using
    b.read (S:=∅) (Y:=fun _ => Comparison.Test.sure N) (by simp) (fun i => sensitive_sure i r)

end YMCS.Marked.Shell.LocalPhase
end
