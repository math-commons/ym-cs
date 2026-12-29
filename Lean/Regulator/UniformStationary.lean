import StationaryGerm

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

variable (old : Solved τ (fine l M) β C A) (ht : 0 < τ)
    (H : Form (bare l M τ (normalizedAction β A) 1 1))

variable {b : ℝ} {G : Expansion l M}

variable (repr : Represents β τ A b G) (p : 0 < b) (s : 0 < σ) (d : σ ≤ 1)
    (a : 0 ≤ t) (e : t ≤ 1/2)
    (u : AngleSlot M → ℝ) (hu : ∀ j, |u j| ≤ 1)

variable (small : ImplicitRows.Small loc (rawMark l M) hr (lin B t) (nl H σ G) (extRows M t))
  {X : Slot l M → OutputSeries M} (costs : Rows loc (rawMark l M) hr (1/2) X)
  (fixed : ImplicitRows.step (lin B t) (nl H σ G) (extRows M t) X = X)


structure Chart (B : Branch l M β τ A) (hr : 0 ≤ r) (σ b t : ℝ)
    (X : Slot l M → OutputSeries M) : Prop where
  rows : Rows loc (rawMark l M) hr (1/2) X
  solves : ∀ u hu, grad l M β τ A (pair σ b t u (value X u hu)) = 0 ∧
    ∀ x, (∀ i, |x i| ≤ 1/2) → grad l M β τ A (pair σ b t u x) = 0 → x = value X u hu
  real : ∀ u hu i, readRows (unitPoint u hu) X i = (value X u hu i:ℂ)
  agrees : ∀ᶠ u in 𝓝 (0:AngleSlot M → ℝ), ∀ hu : ∀ j, |u j| ≤ 1,
      rawPoint (selected B (assemble M ((σ*b*t) • u))) =
        B.center (lift (assemble M ((σ*b*t) • u))) ∧
      ∀ i, evaluate (unitPoint u hu) (recenter X b σ i) =
        rawComponent B i.1 i.2 ((σ*b*t) • u)

lemma tune (J R : ℝ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1/2 ∧ t*R ≤ 1/4 ∧
      ∀ K : ℝ, 0 ≤ K → ∃ v : ℝ, 0 < v ∧
      ∀ σ, 0 < σ → σ ≤ v → σ ≤ 1 ∧ 3*(J*J)*(σ*K) ≤ 1/8 := by
  refine ⟨1/(4+4*|R|),by positivity,?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]; linarith [abs_nonneg R]
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]; linarith [le_abs_self R]
  intro K k
  refine ⟨1/(1+24*J^2*K),by positivity,?_⟩
  intro σ s h
  rw [le_div_iff₀ (by positivity)] at h
  have a : 0 ≤ σ*J^2*K := by positivity
  constructor <;> nlinarith only [h,a,s]

/-- The large input cube is at b, and its force is divided by b.
The rate r and fraction t are fixed even before the force bound.
The final input radius σ b t is independent of volume and depth. -/
theorem uniform_stationary (l : ℕ+) {τ : ℝ} (ht : 0 < τ) :
    ∃ (r t : ℝ) (h : 0 < r), 0 < t ∧ t ≤ 1/2 ∧
    ∀ K : ℝ, 0 ≤ K → ∃ v : ℝ, 0 < v ∧
    ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ},
    Solved τ (fine l M) β C A → ∀ B : Branch l M β τ A,
    ∀ {b σ : ℝ}, 0 < b → 0 < σ → σ ≤ v →
    ∀ G : Expansion l M, Represents β τ A b G → Rows loc (marks l M) h.le K G →
    ∃ X, Chart B h.le σ b t X := by
  obtain ⟨_,_,α,J,R,_,f,g⟩ := actual_rows l ht
  obtain ⟨t,a,e,y,z⟩ := tune J R
  refine ⟨α/2,t,by positivity,a,e,?_⟩
  intro K k
  obtain ⟨v,c,q⟩ := z K k
  refine ⟨v,c,?_⟩
  intro N β C A old B b σ p s u G repr row
  obtain ⟨d,j⟩ := q σ s u
  obtain ⟨H,_,m,bnd⟩ := g old B
  have h : 0 ≤ α/2 := by positivity
  have w := fit H h B bnd (by linarith : α/2 ≤ α) (inverse_moment H f m)
    a.le e y s d k j row
  obtain ⟨X,o,x⟩ := ImplicitRows.solve _ _ _ _ _ _ w
  refine ⟨X,o,fun i hi => on_cube h B old ht H repr p s d a.le e i hi w o x,
    fun i hi => real_value h B old ht H repr p s d a.le e i hi w o x,
    germ h B old ht H repr p s d a.le e w o x⟩


end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
