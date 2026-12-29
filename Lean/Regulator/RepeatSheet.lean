import RepeatPower
import RepeatLog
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
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}

def Sheets (U : Field M) (V : Field N) :=
  ∃ b : Site N ≃ Site M × Bool, ∀ y, Same (b y).1 y U V

lemma Sheets.twice {E : Type} [AddCommMonoid E] (a : Sheets U V)
    (f : Site M → E) (g : Site N → E)
    (w : ∀ x y, Same x y U V → f x = g y) :
    ∑ y, g y = (∑ x, f x) + ∑ x, f x := by
  obtain ⟨b,h⟩ := a
  calc
    _ = ∑ y, f (b y).1 := sum_congr rfl fun y _ => (w _ _ (h y)).symm
    _ = ∑ z : Site M × Bool, f z.1 := b.sum_comp (fun z => f z.1)
    _ = _ := by rw [Fintype.sum_prod_type]; simp [two_smul,sum_add_distrib]

lemma Sheets.cost (a : Sheets U V) : energy V = energy U + energy U := by
  unfold energy
  refine a.twice _ _ fun x y j => sum_congr rfl fun i _ => ?_
  have w (k : Axis) : U (x,k) = V (y,k) := by simpa only [at_zero] using j 0 k
  have p (i k : Axis) : U (step x i,k) = V (step y i,k) := by
    simpa only [at_next,at_zero] using j (0+e i) k
  simp only [face,w,p]

lemma Sheets.sizes (a : Sheets U V) : count N = 2*count M := by
  obtain ⟨b,_⟩ := a
  simp [count,Fintype.card_congr b,mul_comm]

lemma Sheets.powers (a : Sheets U V) (h : Tall (2*n+1) M) (j : Tall (2*n+1) N) :
    (residual V^n).trace = (residual U^n).trace + (residual U^n).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type]
  exact a.twice _ _ fun x y w =>
    sum_congr rfl fun c _ => sum_congr rfl fun s _ => diagonal w h j (c,s)

lemma Sheets.terms (a : Sheets U V) (h : Tall (2*n+1) M) (j : Tall (2*n+1) N) :
    ∑ i ∈ range n, summand (residual V) i =
      (∑ i ∈ range n, summand (residual U) i) + ∑ i ∈ range n, summand (residual U) i := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have p : 2*(i+1)+1 ≤ 2*n+1 := by have := mem_range.mp hi; omega
  rw [summand,summand,a.powers (n := i+1) (fun k => p.trans (h k))
    (fun k => p.trans (j k)),smul_add]

end Repeated

end
end YMCS.Torus.Vacuum.Forest
