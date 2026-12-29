import CloverResponseCloud
/-! Refresh all outgoing links in an arbitrary region while retaining its exterior. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}

def refresh (S : Set (Site N)) (U V : Field N) : Field N :=
  fun e => if e.1 ∈ S then V e else U e

lemma refreshed (S : Set (Site N)) (U V W : Field N) :
    refresh S (refresh S U V) W = refresh S U W := by
  funext e
  simp only [refresh]
  split <;> rfl

lemma refresh_diag (S : Set (Site N)) (U : Field N) : refresh S U U = U := by
  funext e
  simp [refresh]

lemma refresh_cont (S : Set (Site N)) :
    Continuous (fun p : Field N × Field N => refresh S p.1 p.2) := by
  apply continuous_pi
  intro e
  simp only [refresh]
  split <;> fun_prop

theorem refresh_law (S : Set (Site N)) :
    MeasurePreserving (fun p : Field N × Field N => refresh S p.1 p.2)
      ((prior N).prod (prior N)) (prior N) := by
  letI : (prior N).IsHaarMeasure := Measure.pi.isHaarMeasure _
  letI : ((prior N).prod (prior N)).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  apply Bridge.preserve (refresh_cont S) (refresh_diag S 1) _ (fun U => ⟨(U,U),refresh_diag S U⟩)
  intro a b
  funext e
  simp only [refresh,Prod.fst_mul,Prod.snd_mul,Pi.mul_apply]
  split <;> rfl

def Detached (S : Set (Site N)) (f : Field N → ℂ) :=
  ∀ U V, f (refresh S U V) = f U

end YMCS.Marked.Replicas
end
