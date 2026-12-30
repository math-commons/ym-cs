import WSignedBoth
/-! Simultaneous convergence of actual sharp and Fourier pairs at an arbitrary integer level. -/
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

namespace IntegerLevel
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.Signal (paired mean_invariant rebased_kernel)
variable {β : ℝ} {a b : ℕ} {j : ℤ}

def PairLimit (M : ℕ → Shape) (b : ℕ → ℝ) (j : ℤ) (a : ℕ → ℕ)
    (G D : ℝ → ℝ) (m : Index) :=
  (∀ᶠ n in atTop, ∀ x : Site (M n), shapeMean (b n) j (squareLoop x 0 1 (a n)) ≠ 0) ∧
  (∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ u : ℕ → ℤ, Near (span M) atTop u t →
    Tendsto (fun i => reading (M i) (b i) j (a i) (a i) 0 (u i)) atTop (𝓝 (G t:ℂ)) ∧
    Tendsto (fun i => mode (M i) (b i) j (a i) m (u i)) atTop (𝓝 (D t:ℂ))) ∧
  Dynamic G ∧ ContinuousOn D (Set.Ioo 0 1) ∧ (∀ t ∈ Set.Ioo (0:ℝ) 1, 0 ≤ D t) ∧
    Odd (m 0) ∧ ∃ s ∈ Set.Ioo (0:ℝ) (1/2), D (1/2) < D s ∧ G (1/2) < G s

variable {φ : ℕ → ℕ}

theorem physical
    (w : Witness l j.natAbs h θ α z φ) :
    ∃ G D m, PairLimit (Mesh l h ∘ φ) (ScaleAt l h z ∘ φ) j (side l h.val (10*α) ∘ φ)
      G D m := by
  obtain ⟨G,R,m,s,g,_,d,A,o,e,c,b⟩ := w
  refine ⟨G,fun t => (curve R 0 m t).re,signed j m,?_,?_,d,?_,?_,signed_odd _ o,s,e,c,b⟩
  · filter_upwards [priced_later (A.tests 0)] with n a
    exact fun x => live a x
  · intro t y u q
    exact ⟨axis_limit A 0 g y q,mode_limit A 0 m y q⟩
  · have a : ContinuousOn (curve R 0 m) (Set.Ioo 0 1) :=
      (A.continuous 0 0 _ _).sub continuousOn_const
    exact Complex.continuous_re.comp_continuousOn a
  · exact fun t y => (Complex.nonneg_iff.mp (curve_pos A 0 m y)).1

#print axioms physical

end IntegerLevel
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
