import WModeGrid
/-! Both time parities give midpoint convexity for an arbitrary complex spatial weight. -/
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
variable {β θ c : ℝ} {a : ℕ} {t u : ℤ}

lemma gram (p : Priced N β k a θ) {A : Type} [Fintype A] (x : A → ℤ)
    (s : ∀ i, 0 ≤ x i ∧ x i+x i < (N 2).val) {d : ℤ} (e : d = 0 ∨ d = 1)
    (F : Area → ℂ) :
    LinkRP.formPositive (fun i j => signal N β k a (x i+x j+d) F) := by
  obtain ⟨j,b⟩ := Countable.exists_injective_nat (Plane.Base N)
  let C := fun n => atPlace (Function.invFun j n) a
  let I := fun r : A × Plane.Base N => j r.2
  let X := fun r : A × Plane.Base N => x r.1
  have n (r : A × Plane.Base N) : shapeMean β k (C (I r)).toContour ≠ 0 := by
    simp only [I,C,Function.leftInverse_invFun b _]
    exact (placed_mean _ _).trans_ne p.live
  have w := center (mixedVacuum p.box p.inv C I X e (fun r => s r.1) n)
  have h := stencil_positive w (fun _ => weights N F)
  simpa only [I,C,X,Function.leftInverse_invFun b _,signal,kernel,spatial,displacement] using h

theorem midpoint (p : Priced N β k a θ) (F : Area → ℂ)
    (i : 0 < t) (j : t < (N 2).val) :
    2*(signal N β k a ((N 2).val/2) F).re ≤
      (signal N β k a t F).re + (signal N β k a ((N 2).val-t) F).re := by
  obtain ⟨n,h⟩ := p.box 2
  unfold endIndex at h
  let S : ℤ := (N 2).val
  let x := t/2
  let y := (S-t)/2
  let d := t%2
  have w : ∀ r : Fin 2, 0 ≤ ![x,y] r ∧ ![x,y] r + ![x,y] r < S := by
    intro r
    fin_cases r <;> simp [x,y,S] <;> omega
  have l := gram p ![x,y] w (d:=d) (by dsimp [d];omega) F ![1,-1]
  have a₀ : x+x+d=t := by dsimp [x,d];omega
  have a₁ : x+y+d=S/2 := by dsimp [x,y,d,S];omega
  have a₂ : y+y+d=S-t := by dsimp [y,d,S];omega
  have a₃ : y+x+d=S/2 := by rw [add_comm y x,a₁]
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,a₀,a₁,a₂,a₃,
    map_neg,map_one,neg_mul,mul_neg,one_mul,mul_one,neg_neg] at l
  have b := (Complex.nonneg_iff.mp l).1
  simp only [Complex.add_re,Complex.neg_re,S] at b
  linarith only [b]

#print axioms midpoint

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
