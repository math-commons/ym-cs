import OrbitFamily
import TwinGap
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

lemma own_pull (s : Rect M M) (u : AngleBox M p.c) :
    pulledBox s u = u := by
  have e (x : Site M) : s.project x = x := by
    have h : Rect.basepoint M x = x := by
      funext i
      exact ZMod.natCast_zmod_val _
    simpa only [h] using s.back x
  apply Subtype.ext
  funext i
  change u.val ((s.project i.1.1,i.1.2),i.2) = _
  rw [e]

lemma Approaches.self (z : Approaches p γ D σ T₀ F n P)
    (t : T₀ ≤ T) (y : F ≤ exp (σ*T/2))
    (m : SideFloor 1 T M) (v : ReadAt p γ D M F n J)
    (u : AngleBox M p.c) :
    ‖(Forest.count M:ℂ)*P u - anchoredLog p J u‖ ≤ Forest.count M*(2*exp (-(σ*T))) := by
  have s : Rect M M := fun _ => dvd_refl _
  have b := z _ t y s m v u
  rw [own_pull,norm_sub_rev] at b
  rw [← per_total,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Forest.count_pos _)]
  exact mul_le_mul_of_nonneg_left b (Forest.count_pos _).le

lemma Approaches.nearby (z : Approaches p γ D σ T₀ F n P)
    (t : T₀ ≤ T) (y : F ≤ exp (σ*T/2))
    (m : SideFloor 1 T M) (v : ReadAt p γ D M F n J)
    (q : Anchor p J (anchoredLog p J))
    (d : Forest.count M*(2*exp (-(σ*T))) ≤ 1) :
    Nearest p J (weightAt P) (2*(Forest.count M*(2*exp (-(σ*T))))) := by
  rintro U h u ⟨g,e⟩
  have b : reducedAt p J U = Complex.exp (anchoredLog p J u) := by
    rw [v.inside h e,q.2.2.2 u,mul_div_cancel_left₀ _ q.2.2.1]
  rw [b]
  exact close_exp (z.self t y m v u) d

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
