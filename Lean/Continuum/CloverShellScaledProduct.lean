import CloverShellBinPrice
/-! After a deterministic scaling, the total-variation bound holds for the exact observables. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Forest Torus.Vacuum.Comparison
variable {w : Field N → ℝ} {C D t u z B : ℝ} {L : Period} {x : Site N}
variable {ι : Type*} {l : Filter ι} {r : ι → Mesh 1}
variable {F H : Field N → ℂ} {s α A : ℝ} {m : ℕ}
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (half_conj)
variable {P : ℝ}

lemma array_eq_shift (g : 0 < a) (k : ℤ) (p : Fin n → Label)
    (x : Fin n → Site N) (y : Fin n → Site M) (U : Field N) :
    a^(3*n) * ‖array a k p x y U‖ =
      ‖shifted (beta 1 a) p x (fun i => target (beta 1 a) k (p i) (y i)) U‖ := by
  rw [array,Finset.prod_div_distrib,prod_const,card_univ,Fintype.card_fin,norm_div,
    norm_pow,norm_pow,Complex.norm_real,Real.norm_of_nonneg g.le,pow_mul,
    mul_div_cancel₀ _ (by positivity)]
  rfl

theorem array_cost (g : 0 < a) (h : FaceControl N (beta 1 a) k P) (v : 0 ≤ B)
    (j : PairHeat M (beta 1 a) k B) (hn : 1 ≤ n)
    (p : Fin n → Label) (x : Fin n → Site N) (y : Fin n → Site M) :
    a^(3*n) * variationOf (beta 1 a) k (fun U => ‖array a k p x y U‖) ≤
      momentBound (ratio N (beta 1 a) k) (2 * ratio M (beta 1 a) k * B) P n := by
  have t : 0 < beta 1 a := by unfold beta; positivity
  have e := center_bound t h v j hn p x y
  simp only [← array_eq_shift g k p x y,variationOf,mul_left_comm _ (a^(3*n)),
    integral_const_mul,mul_div_assoc] at e
  exact e

end YMCS.Marked.Shell
end
