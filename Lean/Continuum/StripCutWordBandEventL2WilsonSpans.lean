import StripCutWordBandEventL2WilsonForm
import StripCutWordBandEventL2WilsonScalar
/-! Two dense test families. Finite sums of coordinate monomials and finite univariate power sums on the trace interval. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}
namespace Wilson
open Vacuum Vacuum.Slice.Continuation
variable {N : Shape} {ρ : Measure X} {c : ℝ}

def powers (n : ℕ) : C(Interval,ℝ) := ⟨fun t => t.val ^ n,by fun_prop⟩

lemma power_expansion (p : Polynomial ℝ) :
    singlePoly p = linear powers (Finset.range (p.natDegree+1)) p.coeff := by
  ext x
  exact Polynomial.eval_eq_sum_range x.val

variable [TopologicalSpace X] {σ ι : Type}

def mon (b : σ → C(X,ℝ)) (m : σ →₀ ℕ) : C(X,ℝ) :=
  m.prod (fun i k => b i ^ k)

def sums (b : ι → C(X,ℝ)) (q : Finset ι × (ι → ℝ)) := linear b q.1 q.2

omit [MeasurableSpace X] in
lemma expansion (b : σ → C(X,ℝ)) (p : MvPolynomial σ ℝ) :
    poly b p = linear (mon b) p.support (fun m => MvPolynomial.coeff m p) := by
  unfold poly
  conv_lhs => rw [p.as_sum,map_sum]
  ext x
  let E : C(X,ℝ) →ₐ[ℝ] ℝ := ContinuousMap.evalAlgHom ℝ ℝ x
  change E (∑ m ∈ p.support, MvPolynomial.aeval b
    (MvPolynomial.monomial m (MvPolynomial.coeff m p))) = _
  rw [map_sum]
  simp only [MvPolynomial.aeval_monomial,linear,ContinuousMap.coe_mk]
  refine sum_congr rfl fun m _ => ?_
  rw [map_mul,AlgHom.commutes]
  rfl

theorem power_near : Near (sums powers) := by
  intro f δ h
  obtain ⟨p,u⟩ := single_near f δ h
  rw [power_expansion] at u
  exact ⟨(Finset.range (p.natDegree+1),p.coeff),u⟩

omit [MeasurableSpace X] in
theorem mon_near [CompactSpace X] {b : σ → C(X,ℝ)} (e : Separates b) :
    Near (sums (mon b)) := by
  intro f δ h
  obtain ⟨p,u⟩ := poly_near e f δ h
  rw [expansion] at u
  exact ⟨(p.support,fun m => MvPolynomial.coeff m p),u⟩

end Wilson

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
