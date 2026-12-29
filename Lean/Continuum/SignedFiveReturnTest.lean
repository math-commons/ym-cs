import SignedFiveMarch
/-! Express the complete accepted-channel mass by a single test on the original grid. -/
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

def returnTest {N : Shape} : {M : Shape} → Channel N M → Comparison.Test M → Comparison.Test N
  | _, .stay, X => X
  | _, .step C P p, X => returnTest C (Comparison.Test.back P p X)

def finalTest (A : Channel N M) := returnTest A (Comparison.Test.sure M)

lemma inspect_return (A : Channel N M) (h : Integrable F (prior N)) (g : Comparison.Test M) :
    inspect (A.send F) g = inspect F (returnTest A g) := by
  induction A with
  | stay => rfl
  | @step o M s C P p ih =>
    change inspect (P.applyK s (C.send F)) g = inspect F (returnTest C (Comparison.Test.back P p g))
    rw [← ih]
    exact Comparison.Test.adjoint P g p (C.send_int h)

theorem integrate_return (A : Channel N M) (h : Integrable F (prior N)) :
    (∫ V, A.send F V ∂prior M) = inspect F (finalTest A) := by
  simpa only [inspect,Comparison.Test.sure,one_smul,finalTest] using
    inspect_return A h (Comparison.Test.sure _)

theorem return_weigh (A : Channel N M) (h : Integrable (initDensity q k F) (prior N)) :
    (∫ V, A.send (initDensity q k F) V ∂prior M) = weigh (beta 1 q.a) k (finalTest A) F := by
  rw [integrate_return A h,inspect_start]

end YMCS.Marked.Shell.LocalPhase
end
