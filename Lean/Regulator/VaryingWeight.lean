import RealWhitening

open Matrix Filter Finset
open scoped Topology ComplexConjugate
namespace YMCS.Torus.Vacuum.Slice
open Prediction Cells Schur.Estimate LatticePaths
open scoped Classical
noncomputable section
variable (l : ℕ+) (M : Shape)

variable {l M}

def haarSin (Y : Space2 l M) :=
  ∏ i, (if ‖Y i‖ = 0 then (1:ℝ) else Real.sin ‖Y i‖ / ‖Y i‖)^2

def restoreGaussian (X : Modes l M) := Real.exp (‖(WithLp.toLp 2 X : Space2 l M)‖^2 / 2)

/-- Real integrand relative to its value at the center. D is the
previous unnormalized weight, pulled back to the raw slice. The
kernel normalizer and the constant Jacobian are in the stationary
factor, outside this ratio. -/
def varying {F : Field (fine l M) → ℝ} {τ : ℝ} {V : Field M} {U : Field (fine l M)}
    (W : Form (bare l M τ F V U)) (D : Field (fine l M) → ℂ)
    (t : ℝ) (X : Modes l M) :=
  let Y := offset W t X
  let Z := displace l M U Y.ofLp
  (D Z / D U) * (Real.exp ((distance l M U V - distance l M Z V) / (τ * t^2)) : ℂ)
    * haarSin Y * restoreGaussian X

lemma restore_pair (g : Frames M) (X : Modes l M) :
    restoreGaussian (fun i => high l M g i (X i)) = restoreGaussian X := by
  have e := (change l M g).norm_map (WithLp.toLp 2 X : Space2 l M)
  exact congrArg (fun r : ℝ => Real.exp (r^2/2)) e

lemma haar_pair (g : Frames M) (Y : Space2 l M) :
    haarSin (change l M g Y) = haarSin Y := by
  refine prod_congr rfl fun i _ => ?_
  have e : ‖change l M g Y i‖ = ‖Y i‖ := (high l M g i).norm_map _
  rw [e]

variable {τ : ℝ} {F : Field (fine l M) → ℝ} {V : Field M}
    {U : Field (fine l M)} {g : Frames M}
    (W : Form (bare l M τ F V U))
    (W' : Form (bare l M τ F (rotate g V) (rotate (expand l M g) U)))
    (h : Previous F U g)

def agrees (D : Field (fine l M) → ℂ) (g : Frames M) (U : Field (fine l M)) :=
  D (rotate (expand l M g) U) = D U

include h
theorem varying_pair (D : Field (fine l M) → ℂ) (t : ℝ) (X : Modes l M)
    (start : agrees D g U)
    (last : agrees D g (displace l M U (offset W t X).ofLp)) :
    varying W' D t (fun i => high l M g i (X i)) = varying W D t X := by
  unfold agrees at start last
  simp only [varying,displaced_pair W W' h t X,equal_distance,start,last,restore_pair]
  rw [offset_pair W W' h t X,haar_pair]

end
end YMCS.Torus.Vacuum.Slice
