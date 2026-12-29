import CloverShellScaledProduct
/-! Uniform absolute moment estimates across all orders and all lists of sites for sufficiently fine grids. -/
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

def facePrice (k : ℤ) (A δ : ℝ) (r : Mesh 1) :=
  A + 11/2 * halfCost k δ r + Real.log (ratio r.sides (beta 1 r.a) k)

def localPrice (k : ℤ) (B A δ : ℝ) (r : Mesh 1) (n : ℕ) :=
  let z := ratio r.sides (beta 1 r.a) k
  momentBound z (2*z*B) (facePrice k A δ r) n

def finiteMoment (k : ℤ) (r : Mesh 1) (p : Fin n → Label) (x : Fin n → Site r.sides) :=
  r.a^(3*n) * variationOf (beta 1 r.a) k (fun U => ‖array r.a k p x x U‖)

theorem local_moment (k : ℤ) (l : L ∈ sizes) :
    ∃ B A δ : ℝ, 0 < B ∧ 0 < A ∧ 0 < δ ∧ ∀ᶠ r : Mesh 1 in approach thermalNode L,
      ∀ n : ℕ, 1 ≤ n → ∀ (p : Fin n → Label) (x : Fin n → Site r.sides),
        finiteMoment k r p x ≤ localPrice k B A δ r n := by
  obtain ⟨B,v,t⟩ := tight k
  obtain ⟨δ,A,b,d,q⟩ := variation_faces k l
  refine ⟨B,A,δ,v,d,b,?_⟩
  filter_upwards [t L l,q] with r e h n hn p x
  exact array_cost r.pos h v.le e.1 hn p x x

theorem pure_moment (l : L ∈ sizes) :
    ∃ B A : ℝ, 0 < B ∧ 0 < A ∧ ∀ᶠ r : Mesh 1 in approach thermalNode L,
      ∀ n : ℕ, 1 ≤ n → ∀ (p : Fin n → Label) (x : Fin n → Site r.sides),
        finiteMoment 0 r p x ≤ momentBound 1 (2*B) A n := by
  obtain ⟨B,v,t⟩ := tight 0
  obtain ⟨A,d,q⟩ := pure_faces l
  refine ⟨B,A,v,d,?_⟩
  filter_upwards [t L l,q] with r e h n hn p x
  simpa only [finiteMoment,ratio_zero _ (beta_pos r).le,mul_one] using array_cost r.pos h v.le e.1 hn p x x

end YMCS.Marked.Shell
end
