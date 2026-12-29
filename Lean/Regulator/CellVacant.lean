import CellPlanes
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

open WilsonSlice TimeCycle
open scoped Kronecker

namespace Plane
open Vacuum.Forest.Coupling
variable {N : Shape} {n j r : ℕ} {β : ℝ} {F : AllMat (Row N) → Mat J}

open Strip
variable {s : ℕ}
abbrev panelWidth (r s : ℕ) := r+1+s
def beforeGap (a : Interior N (panelWidth r s)) : Interior N r :=
  left (n := s) rfl a
def afterGap (a : Interior N (panelWidth r s)) : Interior N r :=
  mirror (left (n := s) rfl a)

lemma before_meas : Measurable (beforeGap (N := N) (r := r) (s := s)) := by
  unfold beforeGap left
  fun_prop

lemma after_meas : Measurable (afterGap (N := N) (r := r) (s := s)) :=
  mirror_meas.comp before_meas

variable (e : (N 2).val = panelWidth r s + 1 + panelWidth r s + 1)
    {a : ℕ} {p : 0 ≤ β} {h : Amplifies (fun z => z^a) F}
    (T : Gate (model p j h) I) [DecidableEq I]

theorem gap_mixed (f g : Mask (Interior N r)) :
    let U := T.heat (sides N) ^ (s+1)
    trace (U * (T.value (sides N) g)ᴴ * (U * T.value (sides N) f)) =
      ∫ X, charge β j a X * (f.f (beforeGap (early e X)) : ℂ) *
        (g.f (afterGap (right (m := panelWidth r s) rfl (openAt (slices e X)))) : ℂ) ∂prior N := by
  have q : MeasurePreserving (grouping e) (prior N)
      (periodic (sides N) (upright N) (panelWidth r s+1+panelWidth r s)) := split_law e
  dsimp only
  rw [← T.reverse_value,← T.powers,← T.join rfl,← T.join rfl,← T.join rfl,
    T.cyclic,← q.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  simp only [concat_eq,Mask.empty,mul_one,Complex.real_smul,Complex.ofReal_mul]
  change (_ * _ : ℂ) * (model p j h).walk (links e X) (line e X) = _
  rw [charged_identity e]
  rw [mul_comm (_ * _ : ℂ),← mul_assoc]
  rfl

end Plane

end Bridge

end
end YMCS.Torus
