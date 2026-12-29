import TwinOrbit
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

open YMCS.SignedCover.TiltDisk
variable {J : Laws M} {J' : Laws N} {s : Rect M N}


variable {P : AngleBox M p.c → ℂ} {U : Field M}

def glue (p : Setup l τ k) (f : AngleBox M p.c → ℂ) (U : Field M) : ℂ :=
  if h : Forest.flat p.r₀ U ∧ ∃ u, Presents p U u then f h.2.choose else 0

def Agrees (p : Setup l τ k) (f : AngleBox M p.c → ℂ) :=
  ∀ {U}, Forest.flat p.r₀ U → ∀ {u v}, Presents p U u → Presents p U v → f u = f v

lemma Agrees.value {f : AngleBox M p.c → ℂ} (r : Agrees p f) (h : Forest.flat p.r₀ U)
    {u : AngleBox M p.c} (e : Presents p U u) : glue p f U = f u := by
  rw [glue,dif_pos (And.intro h (Exists.intro u e))]
  apply r h _ e
  exact Exists.choose_spec _

lemma outside {f : AngleBox M p.c → ℂ} (h : ¬Forest.flat p.r₀ U) :
    glue p f U = 0 := by
  rw [glue,dif_neg (fun j => h j.1)]

lemma Agrees.preimage {f : AngleBox M p.c → ℂ} (r : Agrees p f)
    (q : SectionOn p M) (S : Set ℂ) :
    glue p f ⁻¹' S = (Laws.flatSet M p.r₀ ∩ seen p M f S) ∪
      ((Laws.flatSet M p.r₀)ᶜ ∩ (fun _ => (0:ℂ)) ⁻¹' S) := by
  ext U
  by_cases a : U ∈ Laws.flatSet M p.r₀
  · obtain ⟨u,h⟩ := q.has (U := U) a
    simp only [Set.mem_preimage,Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff,
      a,not_true_eq_false,false_and,or_false,true_and,r.value a h]
    exact ⟨fun b => ⟨u,h,b⟩,fun ⟨_,j,e⟩ => (r a j h) ▸ e⟩
  simp only [Set.mem_preimage,Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff,
    a,not_false_eq_true,false_and,false_or,true_and,outside (p := p) (U := U) a]

lemma Agrees.measurable {f : AngleBox M p.c → ℂ} (r : Agrees p f)
    (q : SectionOn p M) (b : Continuous f) : Measurable (glue p f) := by
  apply measurable_of_isClosed
  intro S u
  rw [r.preimage q S]
  exact ((Laws.visible M p.r₀).inter (seen_closed p M b u).measurableSet).union
    ((Laws.visible M p.r₀).compl.inter (measurable_const u.measurableSet))

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
