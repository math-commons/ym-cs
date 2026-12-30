import WSignedExcess
/-! A gain in one Fourier channel forces a gain at the original sharp spatial position. -/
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

variable {β : ℝ} {a : ℕ} {t : ℤ}

lemma quadratic (p : Priced N β k a θ) (F : Area → ℂ)
    (i : 0 < t) (j : t < (N 2).val) (r : ℝ) :
    2*r*((signal N β k a t F).re - (signal N β k a ((N 2).val/2) F).re) -
    r^2*(signal N β k a t F).re ≤ (signal N β k a t F).re +
    (signal N β k a ((N 2).val-t) F).re - 2*(signal N β k a ((N 2).val/2) F).re := by
  obtain ⟨n,h⟩ := p.box 2
  unfold endIndex at h
  let S : ℤ := (N 2).val
  let x := t/2
  let y := (S-t)/2
  let d := t%2
  have w : ∀ r : Fin 2, 0 ≤ ![x,y] r ∧ ![x,y] r + ![x,y] r < S := by
    intro r
    fin_cases r <;> simp [x,y,S] <;> omega
  have l := gram p ![x,y] w (d:=d) (by dsimp [d];omega) F ![((1-r:ℝ):ℂ),-1]
  have a₀ : x+x+d=t := by dsimp [x,d];omega
  have a₁ : x+y+d=S/2 := by dsimp [x,y,d,S];omega
  have a₂ : y+y+d=S-t := by dsimp [y,d,S];omega
  have a₃ : y+x+d=S/2 := by rw [add_comm y x,a₁]
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,a₀,a₁,a₂,a₃,
    Complex.conj_ofReal,map_neg,map_one,neg_mul,mul_neg,one_mul,mul_one] at l
  have b := (Complex.nonneg_iff.mp l).1
  simp only [Complex.add_re,Complex.neg_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,mul_zero,add_zero,sub_zero,S] at b
  linarith only [b]

theorem point_inequality (p : Priced N β k a θ)
    (i : 0 < t) (j : t < (N 2).val) (m : Index) (r : ℝ) :
    2*r*gain N β k a t m - r^2*(signal N β k a t (wave m)).re ≤
      2*((kernel N β k a t 0).re-(kernel N β k a ((N 2).val/2) 0).re) := by
  have b := single_le_sum (f:=excessAt N β k a t)
    (fun χ _ => change_nonneg p i j χ) (mem_univ (character N m))
  rw [all_changes p i j] at b
  apply le_trans (quadratic p (wave m) i j r)
  simp only [self_response]
  exact b

#print axioms point_inequality

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
