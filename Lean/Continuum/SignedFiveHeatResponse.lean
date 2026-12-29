import SignedFiveMidpoint
import CloverResponseRegular
/-! The connected Wilson-energy insertion of each individual mark. -/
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
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {x : Fin n → Site N} {p : Fin n → Label} {S : Finset (Fin n)}

variable {i : Fin n} {X : Samples n} {z : ℂ}

def totalHeat (N : Shape) (k : ℤ) (b : ℝ) :=
  Torus.expectation b k (fun U : Field N => (Torus.energy U:ℂ))

def meanDrive (k : ℤ) (x : Site N) (p : Label) (b : ℝ) :=
  baseMean b k x p * totalHeat N k b - Torus.expectation b k (withEnergy (baseY x p))

lemma base_cont (x : Site N) (p : Label) : Continuous (baseY x p) := Y_continuous _ _ _

lemma base_le (x : Site N) (p : Label) (U : Field N) : ‖baseY x p U‖ ≤ 1 :=
  Y_bound zero_le_one U x p

lemma attached_cont (a : Continuous F) : Continuous (withEnergy F) :=
  (Complex.continuous_ofReal.comp energy_continuous).mul a

lemma total_cont (N : Shape) (k : ℤ) (a : 0 < b) : ContinuousAt (totalHeat N k) b :=
  avg_cont k (Complex.continuous_ofReal.comp energy_continuous) a.le

lemma meanDrive_deriv (k : ℤ) (x : Site N) (p : Label) (a : 0 < b) :
    HasDerivAt (fun y => baseMean y k x p) (meanDrive k x p b) b :=
  mean_slope a k (base_cont x p).measurable (base_le x p)

lemma meanDrive_cont (k : ℤ) (x : Site N) (p : Label) (a : 0 < b) :
    ContinuousAt (meanDrive k x p) b :=
  (((meanDrive_deriv k x p a).continuousAt).mul (total_cont N k a)).sub
    (avg_cont k (attached_cont (base_cont x p)) a.le)

lemma poly_cont (k : ℤ) (a : 0 < b) (v : Continuous F) :
    ContinuousAt (polyWord k x p S F) b := by
  induction S using Finset.induction_on generalizing F with
  | empty =>
    unfold polyWord
    simp only [prod_empty,mul_one]
    exact avg_cont k v a.le
  | @insert i S e ih =>
    rw [show polyWord k x p (insert i S) F = _ from funext (peel_mean
      (x:=x) (p:=p) i e v k)]
    exact (ih ((base_cont _ _).mul v)).sub
      ((meanDrive_deriv k _ _ a).continuousAt.mul (ih v))

end YMCS.Marked.Shell.LocalPhase
end
