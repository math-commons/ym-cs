import CoordinateDisk

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

namespace Conversion
open Angular
variable (φ : Angular.R → Angular.R) (j : Axis)


def physical (φ : Angular.R → Angular.R) (t : ℝ)
    (u : AngleSlot M → ℝ) (i : AngleSlot M) :=
  t⁻¹ * (φ (t • assemble M u i.1) i.2 - t*u i)

def ConversionAt (φ : Angular.R → Angular.R) (t : ℝ)
    (E : AngleSlot M → OutputSeries M) :=
  ∀ (u : AngleSlot M → ℝ) (hu : Box u) i,
    evaluate (unitPoint u hu) (E i) = (physical φ t u i:ℂ)

def field (F : Axis → Series Axis) (i : AngleSlot M) := subst (F i.2) (letters i.1)

theorem field_bound {F : Axis → Series Axis} (e : ErrorRows φ K t F) (M : Shape) :
    Rows (fineMark M) (fineMark M) hr (K*t) (field F) ∧
      ConversionAt (M := M) φ t (field F) := by
  constructor
  · intro i
    have h := (controls (fineMark M) hr {fineMark M i} (fun _ => fineMark M i)
      (F i.2) (letters i.1) (fun _ => by simp) (fit_letter hr i.1)).2
    exact h.trans (by simpa using e.paid i.2)
  intro u hu i
  let v := assemble M u i.1
  have hv : Box v := fun k => hu (i.1,k)
  have z (k) : evaluate (unitPoint u hu) (letters i.1 k) = (v k:ℂ) := by
    rw [letters,letter_eval,mul_one]
    rfl
  have g := apply_rows (fun k => (boundNorm _ _).trans (fit_letter hr i.1 k)) hu hv z (F i.2)
  rw [eval_eq _ _ hu,eval_eq _ _ hv,e.read i.2 _ hv] at g
  rw [field,g,physical]
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_sub]
  rfl

theorem conversions :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ρ in 𝓝[>] (0:ℝ),
      ∀ (M : Shape) (r : ℝ) (hr : 0 ≤ r),
        (∃ T, Rows (fineMark M) (fineMark M) hr (K*ρ) T ∧ ConversionAt Angular.test (ρ/2) T) ∧
        (∃ T, Rows (fineMark M) (fineMark M) hr (K*ρ) T ∧ ConversionAt Angular.undo ρ T) := by
  obtain ⟨K,a,g⟩ := disk _ incoming
  obtain ⟨J,b,f⟩ := disk _ outgoing
  have y : Tendsto (fun t : ℝ => t/2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
        (tendsto_id.div_const (2:ℝ)) (a := (0:ℝ)))
    filter_upwards [self_mem_nhdsWithin] with x h using half_pos (show 0 < x from h)
  refine ⟨K+J,add_nonneg a b,?_⟩
  filter_upwards [y.eventually g,f,self_mem_nhdsWithin] with ρ h z q
  have p : 0 < ρ := q
  obtain ⟨U,u⟩ := h
  obtain ⟨V,v⟩ := z
  intro N s e
  obtain ⟨d,t⟩ := field_bound e _ u N
  obtain ⟨m,n⟩ := field_bound e _ v N
  exact ⟨⟨_,fun i => (d i).trans (by nlinarith),t⟩,⟨_,fun i => (m i).trans (by nlinarith),n⟩⟩

end Conversion
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
