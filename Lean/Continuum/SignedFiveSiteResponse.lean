import SignedFiveSiteBox
import SignedFiveFilteredLaw
/-! Express a mild product as exceptional masks times the complementary mildAlarms. -/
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

def mildAlarms (b : Mild r t E Y) (x : Site N) :=
  if x ∈ E then zeroTest else siteMask (b.loc x).compl

def overrides (b : Mild r t E Y) (x : Site N) := siteMask (b.loc x)

lemma Mild.alarms_at (b : Mild r t E Y) (p : 0 < t) (u : ∀ i, 2*r+1+1 ≤ (N i).val)
    (x : Site N) : PatchSignal (2*r+1+1) (2*r+1) (t/divisor (2*r+1)) (mildAlarms b x) := by
  rw [mildAlarms]
  split
  · exact ⟨fun _ _ _ => rfl,fun _ _ e => (e rfl).elim⟩
  next g => exact patch_of_rare u _ ((b.safe x g).rare p.le) p 0

lemma mild_read (b : Mild r t E Y) (U : Field N) :
    gathered (placeAt r) E (overrides b) U * bypass (placeAt r) (univ \ E) (mildAlarms b) U =
      (hit Y univ).w U := by
  have a : gathered (placeAt r) E (overrides b) U = ∏ x ∈ E, (Y x).w U :=
    prod_congr rfl fun _ _ => site_exact _ _
  have c : bypass (placeAt r) (univ \ E) (mildAlarms b) U = ∏ x ∈ univ \ E, (Y x).w U := by
    refine prod_congr rfl fun x g => ?_
    rw [mildAlarms,if_neg (mem_sdiff.mp g).2,site_exact,Comparison.Test.rest,sub_sub_cancel]
  rw [a,c,mul_comm,prod_sdiff (subset_univ _)]
  rfl

lemma mild_response (b : Mild r t E Y) (q : Mesh 1) (k : ℤ)
    (S : Finset (Site N)) (f : Site N → Probe) :
    response q k (placeAt r) E (univ \ E) (mildAlarms b) (overrides b) S f =
      weigh (beta 1 q.a) k (hit Y univ) (inserted S f) := by
  simp only [response,mild_read,weigh]

end YMCS.Marked.Shell.LocalPhase
end
