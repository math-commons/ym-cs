import PathTravel
import SignedGrid
open Matrix Filter Finset Topology
open scoped Classical ComplexConjugate
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
noncomputable section
open Cells YMCS.Ward.Path YMCS.Ward YMCS.AnalyticHistory
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution
open YMCS.AbsoluteComposition YMCS.MeanSeries YMCS.Evaluation
open YMCS.KernelRows YMCS.Torus.WilsonFree
variable {l : ℕ+} {M : Shape} {r t d K C : ℝ} (h : 0 < r)
variable {X Y : Mat l M} {N j : ℕ} {T : ℝ}

variable {F G H : Field M → ℂ}

def Along (h : 0 < r) (t C : ℝ) (F G : Field M → ℂ) :=
  ∃ X, Eligible h t C X ∧ ∀ᶠ U in 𝓝 (1 : Field M), F U ≠ 0 ∧
    F U * Complex.exp (sumAt X (Link.angular (t/2) U)) = G U

def Ends (t : ℝ) (X Y : Mat l M) (F G : Field M → ℂ) :=
  ∀ᶠ U in 𝓝 (1 : Field M), ∀ p : Box (Link.angular (t/2) U),
    let v := unitPoint _ p
    (ev v X).det = F U ∧ (ev v (X+Y)).det = G U

theorem Along.join (f : Along h t K F G) (g : Along h t C G H) :
    Along h t (K+C) F H := by
  obtain ⟨X,a,x⟩ := f
  obtain ⟨Y,b,y⟩ := g
  refine ⟨X+Y,ratio_add h a b,?_⟩
  filter_upwards [x,y,Link.inside (M := M) (t/2)] with U u v p
  refine ⟨u.1,?_⟩
  have e : sumAt (X+Y) (Link.angular (t/2) U) =
      sumAt X (Link.angular (t/2) U) + sumAt Y (Link.angular (t/2) U) := by
    simp only [sumAt,Pi.add_apply,← Scalar.read _ _ p,map_add,sum_add_distrib]
  rw [e,Complex.exp_add,← mul_assoc,u.2,v.2]

def Pass (l : ℕ+) (h : 0 < r) (t K T : ℝ) (F G : Field M → ℂ) :=
  ∃ X Y : Mat l M, Ready h t K T X Y ∧ Ends t X Y F G

theorem bridge (n : 0 ≤ T) (a : Mesh K T N) (b : Pass l h t K T F G) :
    Along h t ((N:ℝ)*fee l) F G := by
  obtain ⟨X,Y,u,e⟩ := b
  obtain ⟨Z,z,v⟩ := travel h n a u
  refine ⟨Z,z,?_⟩
  filter_upwards [e,Link.inside (M := M) (t/2)] with U w p
  obtain ⟨f,g⟩ := w p
  rw [← f,← g]
  refine ⟨invertible_at h u _,?_⟩
  simp only [sumAt,← Scalar.read _ _ p]
  exact v _
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
