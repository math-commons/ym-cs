import CloverShellCutAccuracy
/-! Uniform pure square integrability of every actual signed-centered product before physical rescaling. No determinant price enters the centering. -/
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

open Torus.Vacuum.Forest
variable {B : ℝ} {q : Mesh 1}

def wordPrice (B C : ℝ) (n : ℕ) := momentBound 1 (amplitude B) C (n+n)

theorem unscaled_square (h : BandCap (beta 1 q.a) k q.sides B) {C : ℝ}
    (t : pureCap q C) (hn : 1 ≤ n) (p : Fin n → Label) (x : Fin n → Site q.sides) :
    power (beta 1 q.a) (rawArray k q p x) ≤ wordPrice B C n :=
  double_cost (beta_pos q) t.2 (amplitude_pos _).le hn p x (centerList k q p x)
    (fun _ => mean_bound (beta_pos q).le h _ _)

def uniformSquare (q : Mesh 1) (k : ℤ) (n : ℕ) (D : ℝ) :=
  Wide q.sides ∧ ∀ (p : Fin n → Label) (x : Fin n → Site q.sides),
    power (beta 1 q.a) (rawArray k q p x) ≤ D

theorem uniform_power (k : ℤ) (h : L ∈ sizes) (hn : 1 ≤ n) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ r in approach thermalNode L, uniformSquare r k n D := by
  obtain ⟨B,v⟩ := band_cap k h
  obtain ⟨C,_,_,_,w⟩ := both_faces h
  refine ⟨|wordPrice B C n|+1,by positivity,?_⟩
  filter_upwards [v,w] with r a b
  exact ⟨a.1,fun p x => (unscaled_square a b.1 hn p x).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))⟩

end Unpaired

end YMCS.Marked.Shell
end
