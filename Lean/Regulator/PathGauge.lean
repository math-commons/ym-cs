import PathValues
open Matrix Filter Finset Topology
open scoped Classical ComplexConjugate
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
noncomputable section
open Cells YMCS.Ward.Path YMCS.Ward YMCS.AnalyticHistory
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution
open YMCS.AbsoluteComposition YMCS.MeanSeries YMCS.Evaluation
open YMCS.KernelRows YMCS.Torus.WilsonFree
variable {l : ℕ+} {M : Shape} {r t d K C : ℝ} (h : 0 < r)
open scoped Matrix.Norms.L2Operator
open YMCS.SpectralRows
variable {θ s : ℝ} {F : Kernel (fine l M)}

open WilsonFree.Layers
variable {X Y : Mat l M} {G : Kernel (fine l M)}

variable (g : Range l h t)

variable (z : Leg l M)

open Conversion
variable {J : ℝ} (ds : Conversion.Disk t J)


def rightField (l : ℕ+) (t : ℝ) (V : Field M) :=
  ∀ p : Box (Link.angular (t/2) V), ∀ i,
    ev (unitPoint _ p) (liftHop l M t i) = WilsonFree.kernel (spread l V) i

include h g ds in
lemma near_field (M : Shape) : ∀ᶠ V in 𝓝 (1 : Field M), rightField l t V := by
  have p : 0 < travelRadius t := mul_pos breadth_pos g.pos
  filter_upwards [represent_boundary h.le p ds (funds h g M)] with V e w i
  obtain ⟨y,u,q⟩ := e w
  rw [hop_value h g _ u i,q]

lemma gauge (D : Domain M) (a : ∀ V ∈ D.carrier, rightField l t V) (u : ℝ) :
    frames D t (line (startAt z t) (slope z t) u) := by
  intro x y _ hx hy f V b c p q
  subst x y
  rw [line_value z _ _ (a _ c hx),line_value z _ _ (a _ b hy),
    spread_covariant,z.time_gauge]

include h g ds in
lemma boundaries :
    Ends t (startAt z t) (slope z t)
      (fun V => (z.beginOp (spread l V)).det) (fun V => (z.endOp (spread l V)).det) := by
  filter_upwards [near_field h g ds M] with V b p
  have a := line_value z (unitPoint _ p) (spread l V) (b p) 0
  have f := line_value z (unitPoint _ p) (spread l V) (b p) 1
  rw [line,zero_smul,add_zero] at a
  rw [line,one_smul,z.last] at f
  exact ⟨(congrArg Matrix.det a).trans (z.first _),congrArg Matrix.det f⟩
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
