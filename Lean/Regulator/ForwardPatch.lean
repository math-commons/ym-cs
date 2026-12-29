import ForwardRegion
import UncutReference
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

/-- The only global gauge statement used by the forward inclusion.
No estimate on the number of patches is used. -/
def SmallFrames (s e : ℝ) (M : Shape) :=
  ∀ V : Field M, flat e V → ∃ g, Small s (rotate g V)

theorem forward_window (chart : Window.Chart Q (δ/t) P)
    (domain : ∀ V, Small s V → V ∈ Q)
    (rows : ∀ V, Small s V → ChartRows P V t q D L)
    (ins : Inscribed a b s) (rep : SmallFrames s ((coarseLimit l r ρ)^2/2) M)
    (log : Chord q ε) (ht : 0 < t) (v : 0 ≤ L) (m : 0 ≤ ε)
    (w : D*(L*ε) ≤ δ) (z : 0 < s) (cost : freeLimit l r ρ + s ≤ q/2) :
    Forward (restrictTo chart.window a b).cut r ρ := by
  intro U V f n
  have y : LowNoise U V ρ := n
  obtain ⟨g,p⟩ := rep V (y.coarse f)
  obtain ⟨u,m₀,e⟩ := ins p
  have l₀ : rotate g V ∈ Slice.Continuation.patch M a b := ⟨u,by simpa using m₀,e.symm⟩
  refine region_accept chart g (domain _ p) l₀ ?_
  exact (rows _ p).cover log ht v m w (rotate_tree (on_project l M U) g)
    (small_mono (y.frame_small f g z p) cost)

theorem lower_faces (l : ℕ+) (u : 0 < q) (v : 0 < d) :
    ∃ r : ℝ, 0 < r ∧ freeLimit l r r < q ∧ (coarseLimit l r r)^2/2 < d := by
  have x : Continuous (fun r => freeLimit l r r) := by
    unfold freeLimit mismatchLimit treeLimit legPrice
    fun_prop
  have y : Continuous (fun r => (coarseLimit l r r)^2/2) := by
    unfold coarseLimit mismatchLimit legPrice
    fun_prop
  have f : ∀ᶠ r : ℝ in 𝓝 (0:ℝ), freeLimit l r r < q :=
    x.continuousAt.eventually (gt_mem_nhds (by simpa [freeLimit,treeLimit,mismatchLimit,legPrice] using u))
  have g : ∀ᶠ r : ℝ in 𝓝 (0:ℝ), (coarseLimit l r r)^2/2 < d :=
    y.continuousAt.eventually (gt_mem_nhds (by simpa [coarseLimit,mismatchLimit,legPrice] using v))
  exact (eventually_mem_nhdsWithin.and
    (show ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), freeLimit l r r < q ∧ (coarseLimit l r r)^2/2 < d
      from (f.and g).filter_mono nhdsWithin_le_nhds)).exists

end
end YMCS.Torus.Vacuum.Forest
