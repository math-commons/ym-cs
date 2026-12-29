import StripCutWordPlane
import StripCutWordDiagonal
/-! The signed cutoff controls each diagonal by one. Matrix positivity then controls every complex combination uniformly throughout the open time interval. -/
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
open MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder Classical
open ObservationGrid (Candidate TrueLimit)
variable {g : ℝ} {k : ℤ} {G : Period → ℝ} {α L : ℕ → ℝ}
    {d : ℕ → ℕ} {σ : ℕ → ℕ → ℕ}
    {P : ℕ → ℕ → MatrixEntries} {Z : ℕ → ℝ → Mixed.Table} {E : ℝ → Mixed.Table}
variable {S : Spectrum F} {ρ : FiniteMeasure ℝ}
variable {Q : ℕ → MatrixEntries} {V : Mixed.Table} {τ : ℕ → ℝ} {ι : ℕ → ℕ}
variable {U : Families α R L d}

def UnitDiagonal (Z : ℕ → ℝ → Mixed.Table) (L : ℕ → ℝ) (h : ℝ) :=
  ∀ i b, 0 < b → b < L i-2*h → ∀ j, (Z i b j j).re ≤ 1

lemma Mesh.unit_diagonal (w : Mesh g k U h σ Z) (p : ∀ i, 0 < α i) (q : 0 < g) :
    UnitDiagonal Z L h := by
  intro i b a l j
  apply le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (w i b a l j j))
  refine .of_forall fun n => ?_
  have c : 0 ≤ Torus.beta g (α (σ i n)) :=
    (div_pos (by norm_num) (mul_pos (p _) q)).le
  exact entry_le_one c k (U j i (σ i n)) _ _

lemma WordSeries.upper (w : WordSeries S L k μ h P Z) (c : UnitDiagonal Z L h)
    (D : Finset ℕ) (z : ℕ → ℂ) (i : ℕ) (a : 0 < b) (l : b < L i-2*h) :
    corr S L (direction k P D z) μ h i b ≤ Mixed.cost D z := by
  have y := (w.gram i b a l).dominate D z
  rw [w.formula i b a l,Complex.ofReal_re] at y
  refine y.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _))
  exact mul_le_of_le_one_right (sq_nonneg _) (c i b a l j)

lemma sum_inside {Q : MatrixEntries} (u : HeatList f X) (p : 0 < t)
    (c : Bounded Q C) (m : 0 < μ) (a : 0 < b) (l : b < t-2*h) :
    Summable (pairTerms Q X μ h t b) := by
  have v := (pair_sum c u (a.trans l) m a.le l).mul_left (factor X t h)
  exact v.congr (fun i => (factor_pair u p (a.trans l) Q μ b i).symm)

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
