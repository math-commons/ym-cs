import SignedFiveReadCurve
import SignedFiveCurveJet
import SignedFiveCellCount
import SignedFiveSampleLimit
/-! Uniform at each fixed multiplicity, including coincident lattice positions. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {ε w : ℝ} {X : Samples n}

variable {ι : Type} {G₁ : Filter ι} {Q : ι → Mesh 1} {u₁ : ι → ℝ}

theorem word_bound (k : ℤ) (p : Fin n → Label) (l : X.1 ∈ sizes) :
    BetaBound (approach fieldNode X) Observation.grid (4*n) (wordCurve k p) := by
  let h := 4*n+1
  obtain ⟨V,u,r₀⟩ := pays_eventually X.1
  obtain ⟨B,v,e⟩ := cell_census k l (n+h)
  refine ⟨V,scaleFee h n (wordFee (derivBill B h) h n),zero_le_one.trans u,?_⟩
  have t₁ := grid_tends X
  filter_upwards [t₁.eventually r₀,t₁.eventually (wide_eventually l),t₁.eventually e]
    with o y a g
  have j₀ := centered_jet (x:=o.node) (p:=p) (S:=univ) (h:=h)
    (fun _ => cell_pos) v a y g continuous_const (word_empty _) (by simp)
  rw [card_univ,Fintype.card_fin] at j₀
  exact j₀.physical (scale_ge o.grid u) (word_fee_pos (deriv_pos v h) _ _) n

end YMCS.Marked.Shell.LocalPhase
end
