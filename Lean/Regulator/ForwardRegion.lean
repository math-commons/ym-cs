import ForwardWhiten
import ForwardDisplace
import AxialScreen
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open YMCS.TreeQuotient (segment rev)
open YMCS.Ward.Path YMCS.HighForm.Series
open Slice.Continuation Slice.Continuation.Combined.Axial
variable {α δ L ε q a b : ℝ} {Q : Set (Field M)} {P : Window.Sweep l M}

/-- Pointwise data only on the small output patch. The two row
estimates can be proved on different exponential weights. -/
def ChartRows (P : Window.Sweep l M) (V : Field M) (t q D L : ℝ) :=
  ∃ (U : Field (fine l M)) (A : Space2 l M → ℝ) (Z : Form A) (γ α : ℝ),
    OnTree l M U ∧ Small (q/2) U ∧ 0 ≤ γ ∧ 0 ≤ α ∧
    Moment (anchor l M) Z.op γ D ∧
    Moment (anchor l M) (HighForm.root Z.symm) α L ∧
    ∀ X, P V X = displace l M U (offset Z t X).ofLp

theorem ChartRows.cover {V : Field M} (c : ChartRows P V t q D L)
    (log : Chord q ε) (ht : 0 < t) (v : 0 ≤ L) (m : 0 ≤ ε)
    (w : D*(L*ε) ≤ δ) {T : Field (fine l M)} (k : OnTree l M T) (x : Small (q/2) T) :
    ∃ X ∈ Window.balls l M (δ/t), P V X = T := by
  obtain ⟨U,A,Z,γ,α,h,o,a,b,i,j,d₀⟩ := c
  have s (e) : op.d (T e) (U e) < q := by
    have z : op.d 1 (U e) = op.d (U e) 1 := norm_sub_rev _ _
    exact (op.triangle _ 1 _).trans_lt (by linarith only [o e,x e,z])
  obtain ⟨Y,y,d⟩ := log.displacements h k s
  obtain ⟨X,u,rfl⟩ := reverse_whiten i j a b ht v m w Y y
  exact ⟨X,u,(d₀ X).trans d⟩

theorem region_accept (chart : Window.Chart Q (δ/t) P)
    {U : Field (fine l M)} {V : Field M} (g : Frames M)
    (domain : rotate g V ∈ Q) (side : rotate g V ∈ patch M a b)
    (h : ∃ X ∈ Window.balls l M (δ/t),
      P (rotate g V) X = rotate (expand l M g) (project l M U)) :
    (restrictTo chart.window a b).cut.accept U V = 1 := by
  have y := (chart.exact domain _).mpr h
  have r := (chart.window.frames g _ _ (on_project l M U)).mp y
  exact Set.indicator_of_mem (show (project l M U,V) ∈ (restrictTo chart.window a b).region
    from ⟨r,enter_iff.mpr ⟨g,side⟩⟩) (fun _ => (1:ℝ))

end
end YMCS.Torus.Vacuum.Forest
