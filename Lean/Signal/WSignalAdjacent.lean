import WSignalDirectedWindows
/-!
# Unit lattice-time convexity for every physical Fourier character, including the first step
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
namespace BandSignal
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Time.Separation
variable {N : Shape} {k a : ℕ} {β θ γ c δ : ℝ} {u : ℤ}
  (p : Priced N β k a θ)

include p in
lemma adjacent (m : Index) (i : 0 ≤ u) (j : u+2 < (N 2).val) :
    2*(signal N β k a (u+1) (wave m)).re ≤
      (signal N β k a u (wave m)).re + (signal N β k a (u+2) (wave m)).re := by
  let x := u/2
  let y := x+1
  let d := u%2
  have w : ∀ r : Fin 2, 0 ≤ ![x,y] r ∧ ![x,y] r + ![x,y] r < (N 2).val := by
    intro r
    fin_cases r <;> simp [y,x] <;> omega
  have l := gram p ![x,y] w (d:=d) (by dsimp [d];omega) (wave m) ![1,-1]
  have a₀ : x+x+d=u := by dsimp [x,d];omega
  have a₁ : x+y+d=u+1 := by dsimp [y,x,d];omega
  have a₂ : y+y+d=u+2 := by dsimp [y,x,d];omega
  have a₃ : y+x+d=u+1 := by rw [add_comm y x,a₁]
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,a₀,a₁,a₂,a₃,
    map_neg,map_one,neg_mul,mul_neg,one_mul,mul_one,neg_neg] at l
  have b := (Complex.nonneg_iff.mp l).1
  simp only [Complex.add_re,Complex.neg_re] at b
  linarith only [b]

#print axioms adjacent
end BandSignal
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
