import CellFinite
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

namespace Chart
open Strip
variable {r j k : ℕ} {d e : Axis}

open Vacuum.Forest.Coupling Vacuum.Comparison
variable {β : ℝ} {K : ℤ} {s a b : ℕ} {f : Probe}


open YMCS.StripPrice.Cut

open Vacuum.Forest
variable {N D H : Shape}

lemma symmetric (p : Perm) (r : ℕ) (f : Probe) :
    relabel p (reflected r f) = reflected r (relabel p f) := by
  simp only [reflected,rename_expand]
  have ab := p.injective.ne (by decide : (2:Axis) ≠ 0)
  have ac := p.injective.ne (by decide : (2:Axis) ≠ 1)
  have bc := p.injective.ne (by decide : (0:Axis) ≠ 1)
  generalize p 2 = a at *
  generalize p 0 = b at *
  generalize p 1 = c at *
  have w : (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 2 ∧ c = 1) ∨
      (a = 1 ∧ b = 0 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨
      (a = 2 ∧ b = 1 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) := by
    clear * - ab ac bc
    revert a b c
    decide
  rcases w with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    simp only [commute (by decide : (1:Axis) ≠ 2),commute (by decide : (0:Axis) ≠ 2),
      commute (by decide : (1:Axis) ≠ 0)]

/-- Translate a test of links in a natural box to an arbitrary origin. -/
def located {N : Shape} (x : Site N) (f : Probe) : Test N where
  w U := f.f (input (Rigid.slide x U))
  meas := f.meas.comp (input_cont.comp (show Continuous (Rigid.slide x) by
    unfold Rigid.slide; fun_prop)).measurable
  lo U := f.pos _
  hi U := f.hi _

theorem eight_matrices (p : 0 ≤ β) (K : ℤ) (w : Tall (2*(r+1)) N)
    (v : Full (r+1) D) (t : Half (r+1) H)
    (x : Site N) (y : Site D) (z : ∀ d, block r d f) :
    Matrices β K (r+1) H (located x f) (located y (reflected r f)) := by
  refine Filter.Eventually.of_forall fun j => ?_
  rw [Rigid.slide_raw x _ f (fun _ => rfl),Rigid.slide_raw y _ (reflected r f) (fun _ => rfl)]
  apply realize_for p w v t z
  intro u
  rw [symmetric]

end Chart

end Bridge

end
end YMCS.Torus
