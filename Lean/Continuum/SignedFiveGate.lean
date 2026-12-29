import SignedFivePureReadout
import SignedFiveAlarmPower
/-! Selected failures and a variable list of tests still required to pass. -/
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
open Real
variable {i s d g a b u : ℕ} {C δ : ℝ}

variable {n w j : ℕ} {B D H E W t : ℝ} {P Q : Probe → ℕ → ℝ → Prop}
variable {M : Shape} {f : Probe} {σ : Perm} {e : Axis}

variable {ι : Type} {x : ι → Index} {u₀ : ι → Probe}

variable {q : Mesh 1} {c l : ℝ}

open MarkFlow
variable {J : Laws N} {X : Comparison.Test N}
open Torus.Vacuum.Forest Torus.Vacuum.Forest.WilsonBall

variable {X₀ : ι → Comparison.Test N} {T : Field N → ℂ} {Z₀ : ℂ}

def hit (X₀ : ι → Comparison.Test N) (A : Finset ι) : Comparison.Test N where
  w U := ∏ i ∈ A, (X₀ i).w U
  meas := Finset.measurable_prod _ fun i _ => (X₀ i).meas
  lo U := prod_nonneg fun i _ => (X₀ i).lo U
  hi U := prod_le_one (fun i _ => (X₀ i).lo U) (fun i _ => (X₀ i).hi U)

def pass (X₀ : ι → Comparison.Test N) := hit (fun j => (X₀ j).rest)

def gate (X₀ : ι → Comparison.Test N) (A B : Finset ι) : Comparison.Test N where
  w U := (hit X₀ A).w U * (pass X₀ B).w U
  meas := (hit X₀ A).meas.mul (pass X₀ B).meas
  lo U := mul_nonneg ((hit X₀ A).lo U) ((pass X₀ B).lo U)
  hi U := (mul_le_of_le_one_right ((hit X₀ A).lo U) ((pass X₀ B).hi U)).trans ((hit X₀ A).hi U)

def sieveLaw (T : Field N → ℂ) (Z₀ : ℂ) (X₀ : ι → Comparison.Test N) (A B : Finset ι) :=
  tally T (gate X₀ A B).w / Z₀

lemma sieve_split (p : Integrable T (prior N)) (A B : Finset ι) (x : ι)
    (a : x ∉ A) (b : x ∉ B) :
    sieveLaw T Z₀ X₀ A (insert x B) = sieveLaw T Z₀ X₀ A B - sieveLaw T Z₀ X₀ (insert x A) B := by
  have e (U : Field N) : (gate X₀ A (insert x B)).w U =
      (gate X₀ A B).w U - (gate X₀ (insert x A) B).w U := by
    simp only [gate,pass,hit,Comparison.Test.rest,prod_insert a,prod_insert b]
    ring
  simp only [sieveLaw,tally,e,sub_smul,← sub_div]
  rw [integral_sub (test_integrable _ p _) (test_integrable _ p _)]

lemma gate_cost (p : Integrable T (prior N)) (A B : Finset ι) :
    ‖sieveLaw T Z₀ X₀ A B‖ ≤ eventCost (hit X₀ A) T / ‖Z₀‖ := by
  rw [sieveLaw,norm_div]
  refine div_le_div_of_nonneg_right ((event_bound (gate X₀ A B) T).trans ?_) (norm_nonneg _)
  exact integral_mono ((gate X₀ A B).weight p.norm) ((hit X₀ A).weight p.norm) (fun U =>
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ((hit X₀ A).lo U)
      ((pass X₀ B).hi U)) (norm_nonneg _))

end YMCS.Marked.Shell.LocalPhase
end
