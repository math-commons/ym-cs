import StripCutCurvature
/-! Transfer reality, nonnegativity, arc exchange and discrete convexity to the original untruncated signed measure on each lattice. -/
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
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open ObservationGrid (cell roundSize raster round_side Candidate Profile)
open Vacuum.Forest (count)
open scoped Classical
variable {H : Panel} {c δ : ℝ} {m : ℕ}

variable {g β : ℝ} {k : ℤ} {A B : ℕ} {α w : ℕ → ℝ} {G : Period → ℝ}

open Matrix MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
variable {N : Shape} {I J : Type} [Fintype I] [Fintype J]

theorem pair_limit (p : 0 ≤ β) (k : ℤ) (u : SliceTest A B) (m n : ℕ) :
    Tendsto (fun j => (finiteValue β k j u m n : ℂ)) atTop (𝓝 (exactPair β k u m n)) := by
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (.of_forall fun j => ?_) (variation_limit p k (dim (height2 (m+1) (n+1)) A B)))
  obtain ⟨H,_,e⟩ := signed_inserts p k A B j
  rw [dist_comm]
  exact compare_pair p e u m n

lemma real_limit (p : 0 ≤ β) (k : ℤ) (u : SliceTest A B) (m n : ℕ) :
    Tendsto (fun j => finiteValue β k j u m n) atTop (𝓝 (exactPair β k u m n).re) :=
  Complex.continuous_re.continuousAt.tendsto.comp (pair_limit p k u m n)

theorem exact_positive (p : 0 ≤ β) (k : ℤ) (u : SliceTest A B) (m n : ℕ) :
    exactPair β k u m n = ((exactPair β k u m n).re : ℂ) ∧ 0 ≤ (exactPair β k u m n).re := by
  have h := real_limit p k u m n
  refine ⟨tendsto_nhds_unique (pair_limit p k u m n)
    (Complex.continuous_ofReal.continuousAt.tendsto.comp h),ge_of_tendsto h ?_⟩
  refine .of_forall fun j => ?_
  obtain ⟨H,_,e⟩ := signed_inserts p k A B j
  exact finite_positive p e u m n

theorem exact_symmetry (p : 0 ≤ β) (k : ℤ) (u : SliceTest A B) (m n : ℕ) :
    exactPair β k u m n = exactPair β k u n m := by
  refine tendsto_nhds_unique (pair_limit p k u m n) ((pair_limit p k u n m).congr' ?_)
  refine .of_forall fun j => ?_
  obtain ⟨H,_,e⟩ := signed_inserts p k A B j
  obtain ⟨P,h,_,r⟩ := e u
  have s : height2 (n+1) (m+1) = height2 (m+1) (n+1) := by unfold height2; omega
  simp only [finiteValue,← r,s,reflected,h.1.eq]
  rw [Matrix.mul_assoc (H.T^(n+1) * P),trace_mul_comm,← Matrix.mul_assoc]

theorem exact_curvature (p : 0 ≤ β) (k : ℤ) (u : SliceTest A B) (m n : ℕ) :
    2*(exactPair β k u (m+1) (n+1)).re ≤
      (exactPair β k u (m+2) n).re + (exactPair β k u m (n+2)).re := by
  refine le_of_tendsto_of_tendsto ((real_limit p k u _ _).const_mul 2)
    ((real_limit p k u _ _).add (real_limit p k u _ _)) (.of_forall fun j => ?_)
  obtain ⟨H,_,e⟩ := signed_inserts p k A B j
  exact finite_curvature p e u m n

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
