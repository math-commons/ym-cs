import JetProjectedMean
/-!
# Exact Gaussian formulae for the leading local increments

The Gaussian is the conditioned product appearing in the compact step.
Neither the incoming Hessians nor the cutoff have been replaced by
their putative weak-coupling limits.
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace YMCS.Curvature.Jet
open Vertices CountableRows Occurrence Marked.Rows TagMoment TagStep Torus Torus.Vacuum
variable {ι α : Type} [LinearOrder ι] [Fintype ι] [Countable α]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    {n : ℕ} (j : Fin n ↪ ι) (tag : α → Option (Fin n)) (v : α → ℂ)
    (s : Spare P) (row : Row V (twice P s))
    (hv : ∀ a, ‖v a‖ ≤ 1) (hit : Support V j tag)

def quadField (i : Fin n) := F V (twice P s) tag (quad V tag v) i

def gaussian (ι : Type) [Fintype ι] (P : Parameters) : Measure (ι → Colour.Triple) :=
  Conditioned.product volume (P.δ/P.t)

lemma gaussian_prob (ι : Type) [Fintype ι] (P : Parameters) :
    IsProbabilityMeasure (gaussian ι P) := by
  letI := Conditioned.prob (volume : Measure Colour.Triple) (div_pos (P.tp.trans_le P.td) P.tp)
  unfold gaussian Conditioned.product
  infer_instance

def covariance {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (f g : Ω → ℂ) :=
  (∫ X, f X * g X ∂μ) - (∫ X, f X ∂μ) * (∫ X, g X ∂μ)

omit [LinearOrder ι] in
lemma empty_weight : TiltProduct.law (gaussian ι P) (fun _ => 1) = fun _ => 1 := by
  letI := gaussian_prob ι P
  funext X
  simp [TiltProduct.law]

include row hv hit in
theorem gaussian_mean (g : ∀ a, tag a ≠ none → V.p a = 1 → v a = 0 ∨ V.coeff a = 0)
    (i : Fin n) :
    shell (highOrder V) (LocalTag.series V (twice P s) j tag volume i v) 2 =
      ∫ X, quadField V P tag v s i X ∂gaussian ι P := by
  have y := LinearTag.first V (twice P s) j tag (quad V tag v) volume Slice.triple_dim
    row (still_open _ s) hit (quad_bound V tag v hv) i
  refine Eq.trans (tsum_congr (mean_project V P j tag v s row g i)) (y.tsum_eq.trans ?_)
  rw [empty_density]
  change (∫ X, TiltProduct.law (gaussian ι P) (fun _ => 1) X * quadField V P tag v s i X
    ∂gaussian ι P) = _
  simp only [empty_weight,one_mul]

variable (e : Fin 2 ↪ ι) (t : α → Option (Fin 2))

include row hv in
theorem gaussian_pair (support : Support V e t) (g : Stationary V t v) :
    shell (highOrder V) (selection V P e t v s volume) 4 =
      covariance (gaussian ι P) (quadField V P t v s 0) (quadField V P t v s 1) := by
  have y := actual_pair V P e t (quad V t v) s volume Slice.triple_dim row
    (quad_bound V t v hv) support
  refine Eq.trans (tsum_congr (pair_project V P v s row e t g)) (y.tsum_eq.trans ?_)
  rw [empty_density]
  change connected (gaussian ι P) (fun _ => 1) (quadField V P t v s 0) (quadField V P t v s 1) = _
  simp only [connected,tiltMean,empty_weight,one_mul,covariance]

#print axioms gaussian_mean
#print axioms gaussian_pair
end YMCS.Curvature.Jet
end
