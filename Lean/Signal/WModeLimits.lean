import WModeBand
import WilsonSpaceCompactPatch
/-! Each fixed physical frequency has a single continuous response along the original extraction. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open scoped InnerProductSpace
variable {N : Shape} {k : ℕ}

open Time.Separation
variable {M : ℕ → Shape} {b : ℕ → ℝ} {L : ℕ → ℕ → ℕ} {θ : ℝ} {R : Responses}
    (A : TorusLimit M b k L θ R) {p : ℕ} {x : ℕ → ℤ} {t : ℝ}

def curve (R : Responses) (p : ℕ) (m : Index) (t : ℝ) :=
  R p p (window m) (window m) t - 1

def increase (R : Responses) (p : ℕ) (m : Index) (t : ℝ) :=
  (curve R p m t).re - (curve R p m (1/2)).re

include A

lemma center_near : Near (span M) atTop (fun i => ((M i 2).val:ℤ)/2) (1/2) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(A.tests 0).legal] with i e
  obtain ⟨a,b⟩ := center_band e.1 (le_refl (1/2))
  exact le_antisymm a (b.trans_eq (by norm_num))

theorem mode_converges (p : ℕ) (m : Index) (e : t ∈ Set.Ioo (0:ℝ) 1)
    (h : Near (span M) atTop x t) :
    Tendsto (fun i => signal (M i) (b i) k (L i p) (x i) (wave m))
      atTop (𝓝 (curve R p m t)) := by
  refine ((A.limit p p (window m) (window m) t e x h).sub_const (1:ℂ)).congr fun i => ?_
  rw [tested,add_sub_cancel_left]
  refine congrArg (stencil (sample _ _) (sample _ _)) ?_
  funext x y
  rw [plate,displacement]
  rfl

theorem gain_converges (p : ℕ) (m : Index) (e : t ∈ Set.Ioo (0:ℝ) 1)
    (h : Near (span M) atTop x t) :
    Tendsto (fun i => gain (M i) (b i) k (L i p) (x i) m) atTop (𝓝 (increase R p m t)) :=
  (Complex.continuous_re.continuousAt.tendsto.comp (mode_converges A p m e h)).sub
    (Complex.continuous_re.continuousAt.tendsto.comp
      (mode_converges A p m (by constructor <;> norm_num) (center_near A)))

theorem curve_pos (p : ℕ) (m : Index) (e : t ∈ Set.Ioo (0:ℝ) 1) :
    0 ≤ curve R p m t := by
  obtain ⟨l,a,b⟩ := padding e
  have r := (A.tests p).prices.samples t
  apply ge_of_tendsto (mode_converges A p m e r)
  filter_upwards [priced_later (A.tests p),r.band (δ:=pad t) (by linarith) (by linarith)]
    with i d w
  exact real_power d l w m

#print axioms mode_converges
#print axioms gain_converges
#print axioms curve_pos

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
