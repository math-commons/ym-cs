import SignedFiveSiteResponse
/-! Use the same complex normalization for all initial marked densities. -/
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

def initDensity (q : Mesh 1) (k : ℤ) (F : Field N → ℂ) :=
  fun U => density (beta 1 q.a) k U * F U / Z N (beta 1 q.a) k

lemma inspect_start (q : Mesh 1) (k : ℤ) (F : Field N → ℂ) (H : Comparison.Test N) :
    inspect (initDensity q k F) H = weigh (beta 1 q.a) k H F := by
  rw [inspect,weigh,Torus.expectation,← integral_div]
  refine integral_congr_ae (.of_forall fun U => ?_)
  simp only [initDensity,Complex.real_smul]
  ring

lemma start_int (q : Mesh 1) (k : ℤ) (S : Finset (Site N)) (f : Site N → Probe) :
    Integrable (initDensity q k (inserted S f)) (prior N) :=
  (integ _ _ (Complex.continuous_ofReal.measurable.comp (prod_meas S f))
    (inserted_small S f)).div_const _

def Protected (q : Mesh 1) (k : ℤ) (r : ℕ) (t : ℝ) (w j : ℕ) (F : Field N → ℂ) :=
  Shield q r t w j (initDensity q k F) (Torus.expectation (beta 1 q.a) k F)

end YMCS.Marked.Shell.LocalPhase
end
