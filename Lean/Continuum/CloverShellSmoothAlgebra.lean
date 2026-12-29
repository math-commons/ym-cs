import CloverShellSmoothStrand
/-! Uniform Leibniz bounds on a finite window for products with a moving center. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}
variable {w l h : ℕ} {ρ X Y : ℝ}
variable {U V : ℕ → ℂ} {α K : ℝ}

lemma Window.subwindow {k : ℕ} (v : Window d s h α C U) (a : j+k ≤ h) :
    Window d (s+k*d) j α C U := by
  intro r i z
  simpa only [Nat.add_mul,Nat.add_assoc] using v r (k+i) (by omega)

lemma Window.times (a : 0 ≤ α) (u : Window d s h α B U) (v : Window d s h α C V) :
    Window d s h α (2^h*B*C) (U*V) := by
  intro j k z
  have b := (norm_nonneg _).trans u.zero
  have c := (norm_nonneg _).trans v.zero
  refine (product_bound (u.subwindow z) (v.subwindow z)).trans ?_
  gcongr
  · norm_num
  omega

lemma Window.constant (a : 0 ≤ α) {c : ℂ} (q : ‖c‖ ≤ C) :
    Window d s h α C (fun _ => c) := by
  rintro (_|j) k w
  · simpa [variation] using q
  rw [variation_const,norm_zero]
  exact mul_nonneg ((norm_nonneg _).trans q) (pow_nonneg a _)

lemma Window.minus (u : Window d s h α C U) :
    Window d s h α C (fun t => -U t) := by
  intro j k w
  have y : (fun t => -U t) = fun t => (-1:ℂ)*U t := by simp
  rw [y,variation_mul U,norm_mul,norm_neg,norm_one,one_mul]
  exact u _ _ w
end Unpaired

end YMCS.Marked.Shell
end
