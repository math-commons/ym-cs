import StripCutMixTower
/-! All finite complex combinations use the same matrix data and normalization. -/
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
namespace Mixed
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

variable {T : Tower α w g k R x y} {U : ℕ → Tests α R x y}
    {P : ℕ → ℕ → MatrixEntries} {Q : ℕ → MatrixEntries} {M₁ M₂ : ℕ → ℕ}

theorem Admissible.encode (s : Admissible T) (p : ∀ i, 0 < α i) (q : 0 < g)
    (r : 0 < R) (U : ℕ → Tests α R x y) :
    ∃ P : ℕ → ℕ → MatrixEntries, (∀ l i, Bounded (P l i) 1) ∧
    ∀ i m n D z, form D z (draft T U i m n) =
      (normalized (T.list i) (mix D (orient k ∘ z) (fun l => P l i))
        (circumference α R i m n) (duration α R i m) (duration α R i n) : ℂ) := by
  have b (i : ℕ) : 0 ≤ beta g (α i) := (div_pos (by norm_num) (mul_pos (p i) q)).le
  choose P h f using fun i => (s.test i).all_entries (T.read i) (fun l => U l i)
  refine ⟨fun l i => transmit (T.panel i) (P i l),fun l i => h i l,?_⟩
  intro i m n D z
  unfold draft
  rw [f i,kernel_form,Tower.list,circumference,duration,duration,← transmit_sum,
    Reads.ratio (b i) (T.read i) (div_pos (p i) r)]

lemma Admissible.error (s : Admissible T) (p : ∀ i, 0 < α i) (q : 0 < g)
    (r : 0 < R) (U : ℕ → Tests α R x y) (a : StrictMono φ)
    (l : Tendsto (fun i => circumference α R (φ i) (M₁ i) (M₂ i)) atTop (𝓝 t))
    (j h : ℕ) :
    Tendsto (fun i => dist (draft T U (φ i) (M₁ i) (M₂ i) j h)
      (dataTable g k U (φ i) (M₁ i) (M₂ i) j h)) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp a.tendsto_atTop)
  filter_upwards [l.eventually (gt_mem_nhds (lt_add_one t)),
    (tendsto_natCast_atTop_atTop.comp a.tendsto_atTop).eventually (eventually_ge_atTop (t+1))]
      with i x y
  have b : 0 ≤ beta g (α (φ i)) := (div_pos (by norm_num) (mul_pos (p _) q)).le
  rw [dist_comm]
  exact (entry_error b k _ (U j _) (U h _) _ _).trans
    (s.small _ _ (height_enough p r (x.le.trans y))).le

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
