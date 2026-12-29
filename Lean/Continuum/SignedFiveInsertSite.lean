import SignedFiveAugment
/-! Weight the complex density by the inserted sites before splitting on the failure tests. -/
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


open Torus.Bridge
variable {ι : Type}  {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

variable {S : Finset (Site N)} {u₁ : Site N → Probe}

open MarkFlow
variable {δ : ℝ}

open Torus.Vacuum.Forest

variable {R E A B : Finset (Site N)}

def inserted (E : Finset (Site N)) (v : Site N → Probe) := fun U => (siteProd E v U:ℂ)

lemma inserted_small (E : Finset (Site N)) (v : Site N → Probe) (U : Field N) :
    ‖inserted E v U‖ ≤ 1 := by
  rw [inserted,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ siteProd E v U from (hit (examine v) E).lo U)]
  exact (hit (examine v) E).hi U

lemma inserted_integrable (β : ℝ) (k : ℤ) (E : Finset (Site N)) (v : Site N → Probe) :
    Integrable (fun U => density β k U * inserted E v U) (prior N) :=
  integ β k (Complex.continuous_ofReal.measurable.comp (prod_meas E v)) (inserted_small E v)

def accompanied (q : Mesh 1) (k : ℤ) (u v : Site q.sides → Probe) (E : Finset (Site q.sides)) :=
  sieveLaw (fun U => density (beta 1 q.a) k U * inserted E v U)
    (Z q.sides (beta 1 q.a) k) (examine u)

lemma accompanied_value (q : Mesh 1) (k : ℤ) (u v : Site q.sides → Probe)
    (E S : Finset (Site q.sides)) :
    accompanied q k u v E S ∅ =
      Torus.expectation (beta 1 q.a) k (fun U => ((siteProd S u U * siteProd E v U:ℝ):ℂ)) := by
  simp only [accompanied,sieveLaw,tally,gate,pass,hit,prod_empty,mul_one,
    Complex.real_smul,Torus.expectation,Complex.ofReal_mul,inserted,siteProd,examine]
  simp only [mul_left_comm (density _ _ _)]

end YMCS.Marked.Shell.LocalPhase
end
