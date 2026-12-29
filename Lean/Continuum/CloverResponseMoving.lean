import CloverResponseSupport
import CloverResponseSpacing
/-! All intrinsic clover tests eventually have disjoint conditioning regions with fixed positive fractional radii. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}

def rooms (δ : ℝ) (o : Observation 1 n) (i : Fin n) := Region (3*δ) (o.node i)

def probes (k : ℤ) (p : Fin n → Label) (o : Observation 1 n) (i : Fin n) :=
  localQ o.grid.a (beta 1 o.grid.a) k (p i) (o.node i)

lemma grid_tends (X : Samples n) :
    Tendsto Observation.grid (approach (fieldNode (R:=1)) X) (approach thermalNode X.1) := by
  have t : Tendsto fieldNode (approach (fieldNode (R:=1)) X) (𝓝 (0,X)) :=
    tendsto_comap
  exact tendsto_comap_iff.mpr (t.fst_nhds.prodMk_nhds t.snd_nhds.fst_nhds)

theorem moving_islands (h : X ∈ separated n) (b : 0 < δ) (v : Spacing X δ) :
    ∀ᶠ o : Observation 1 n in approach fieldNode X,
      ∀ k : ℤ, ∀ p : Fin n → Label, Islands (rooms δ o) (probes k p o) := by
  filter_upwards [(grid_tends X).eventually (fine_eventually h.1 b),spaced_far v b]
    with o q d k p
  have a (i j : Fin n) (e : i ≠ j) : Isolated (rooms δ o i) (rooms δ o j) :=
    separated_regions q b (d i j e)
  exact ⟨fun i => ((Y_continuous _ _ _).sub continuous_const).div_const _,a,
    fun i j e => outside_Q q b (a i j e) _ _ _ _⟩

end YMCS.Marked.Replicas
end
