import WSignedRegime
/-! A single finite set of integer modes detects every response extracted at these parameters. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open scoped InnerProductSpace
variable {N : Shape} {k : ℕ}
open Time.Separation
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.Signal (coupling_grows small_product)
variable {l : ℕ+} {h : ℕ+} {t θ α z : ℝ}

abbrev Mesh (l : ℕ+) (h : ℕ+) := lattice l (Profile.cube h)
abbrev ScaleAt (l : ℕ+) (h : ℕ+) (z : ℝ) := levelβ l (10*h.val/z)

lemma space_mesh (g : 2 ≤ l.val) {φ : ℕ → ℕ} (i : StrictMono φ) :
    RefinesSpace (Mesh l h ∘ φ) := by
  have b (j : Axis) : Tendsto (fun n => (Mesh l h (φ n) j).val) atTop atTop := by
    refine ((span_grows g (Profile.cube h)).comp i.tendsto_atTop).congr ?_
    intro n
    simp only [Mesh,Function.comp_apply,Profile.span,lattice_length,cube_length]
  exact refines_space (N:=Mesh l h ∘ φ) (b 0) (b 1)

def Detected (l : ℕ+) (k : ℕ) (h : ℕ+) (θ α z : ℝ) :=
  ∃ (δ η : ℝ) (S : Finset Index), 0 < δ ∧ δ < 1/2 ∧ 0 < η ∧
    (∀ m ∈ S, Odd (m 0)) ∧
    ∀ (φ : ℕ → ℕ) (w : ℕ → ℝ) (p : ℕ) (R : Responses),
      StrictMono φ → w p = 10*α →
      TorusLimit (Mesh l h ∘ φ) (ScaleAt l h z ∘ φ) k
        (probeLengths l h.val w ∘ φ) θ R →
      ∃ m ∈ S, ActiveMode R p m (δ^2) δ η

theorem Regime.detected (r : Regime l k h t θ α z) :
    Detected l k h θ α z := by
  obtain ⟨δ,A,B,f,u,v,g,e,p,finite⟩ := r.2
  obtain ⟨S,η,i,o,b⟩ := visible θ u v g e p
  refine ⟨δ,η,S,u,v,i,o,?_⟩
  intro φ w q R mono hq a
  have m := space_mesh (h:=h) r.1.scale mono
  refine b (p:=q) m a (Eventually.frequently ?_)
  filter_upwards [mono.tendsto_atTop.eventually finite,
    (f.mass_limit m).eventually (lt_mem_nhds p)] with n test price
  unfold Certified
  simp only [Function.comp_apply,probeLengths,hq]
  exact test price

#print axioms Regime.detected

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
