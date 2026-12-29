import StripContact
/-! Insertion of a fixed positive margin in the strip matrix and the corresponding change of width. This is exact before taking a limit. -/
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

variable {d : ℕ} {μ h : ℝ} {g : ℝ → ℝ} {S : Spectrum F}
  {L : ℕ → ℝ} {P : ℕ → MatrixEntries}

open MeasureTheory
variable {τ : ℝ}

def addMargin (P : MatrixEntries) (E : ℕ → ℝ) (τ : ℝ) : MatrixEntries :=
  fun i => (exp (-(τ/2)*E i.1) : ℂ) * P i

lemma margin_square (Y : MatrixEntries) (E : ℕ → ℝ) (τ : ℝ) (i : ℕ × ℕ) :
    ‖addMargin Y E τ i‖^2 = exp (-τ*E i.1) * ‖Y i‖^2 := by
  rw [addMargin,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs, sq (exp _),
    ← exp_add,show -(τ/2)*E i.1 + -(τ/2)*E i.1 = -τ*E i.1 by ring]

lemma margin_terms (Y : MatrixEntries) (X : ℕ → ℝ) (μ h L s τ : ℝ) :
    pairTerms (addMargin Y (shifted X μ) τ) X μ (h+τ/2) L s =
      pairTerms Y X μ h L (s+τ) := by
  funext i
  simp only [pairTerms,entry,term,amplitude,margin_square]
  have a (c d : ℝ) :
      exp (2*(h+τ/2)*c) * exp (-τ*d) * exp (-s*(d-c)) =
        exp (2*h*c) * exp (-(s+τ)*(d-c)) := by
    rw [← exp_add,← exp_add,← exp_add]
    congr 1
    ring
  linear_combination prob X L i.1 * ‖Y (i.2,i.1)‖^2 *
    a (shifted X μ i.1) (shifted X μ i.2)

def laterMatrix (S : Spectrum F) (L : ℕ → ℝ) (P : ℕ → MatrixEntries) (μ τ : ℝ) :=
  fun n => addMargin (P n) (shifted (states S L n) μ) τ

lemma margin_bounded {Y : MatrixEntries} {E : ℕ → ℝ}
    (w : Bounded Y C) (e : ∀ i, 0 ≤ E i) (p : 0 ≤ τ) :
    Bounded (addMargin Y E τ) C := by
  have a (i j : ℕ) : ‖addMargin Y E τ (j,i)‖^2 ≤ ‖Y (j,i)‖^2 := by
    rw [margin_square]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p) (e _)))
  have u : Columns (addMargin Y E τ) :=
    fun i => Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => a i j) (w.1 i)
  exact ⟨u,fun i => ((u i).tsum_le_tsum (a i) (w.1 i)).trans (w.2 i)⟩

theorem UniformColumns.margin (w : UniformColumns P) (S : Spectrum F)
    (l : Tendsto L atTop atTop) (m : 0 < μ) (p : 0 ≤ τ) :
    UniformColumns (laterMatrix S L P μ τ) := by
  obtain ⟨C,a⟩ := w
  refine ⟨C,?_⟩
  filter_upwards [l.eventually (eventually_gt_atTop 0),a] with n b v
  exact margin_bounded v (energy_nn (S.heat _ _ b b) m) p

theorem margin_laplace {ν ρ : FiniteMeasure Heat} (p : 0 < τ)
    (w : Plane S L P μ h (heatMoment ρ))
    (v : Plane S L (laterMatrix S L P μ τ) μ (h+τ/2) (heatMoment ν)) :
    (ν : Measure Heat).real aliveᶜ = 0 ∧ Laplace (spectral ν : Measure ℝ) (heatMoment ν) := by
  apply no_contact p (ρ := ρ)
  intro s a
  have e := v s a
  simp only [corr,laterMatrix,margin_terms] at e
  exact tendsto_nhds_unique e (w _ (add_nonneg a p.le))

end Strip

end Exterior
end YMCS.Five
end
