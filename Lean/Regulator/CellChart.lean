import CellWindow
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

abbrev Index := Axis → ℕ
abbrev Input := Index × Axis → SU
abbrev Probe := Mask Input

def block (r : ℕ) (d : Axis) (f : Probe) :=
  ∀ U V : Input, (∀ (x : Index) (i : Axis), x d ≤ r → (i = d → x d < r) → U (x,i) = V (x,i)) →
    f.f U = f.f V

def atRow (r j : ℕ) (b : Bool) (d : Axis) (x : Index) (i : Axis) : Index :=
  fun e => if e = d then
    if b then (2*j+1)*(r+1) + (r - x e - if i = d then 1 else 0)
    else 2*j*(r+1) + x e
    else x e

def view (r j : ℕ) (b : Bool) (d : Axis) (U : Input) : Input :=
  fun a => if b = true ∧ a.2 = d then (U (atRow r j b d a.1 a.2,a.2))⁻¹
    else U (atRow r j b d a.1 a.2,a.2)

lemma view_cont (r j : ℕ) (b : Bool) (d : Axis) : Continuous (view r j b d) := by
  apply continuous_pi
  intro a
  unfold view
  split <;> fun_prop

def expand (r : ℕ) (d : Axis) (k : ℕ) (f : Probe) : Probe where
  f U := ∏ i ∈ range k, f.f (view r i false d U) * f.f (view r i true d U)
  meas := by
    apply Finset.measurable_prod
    intro i _
    exact (f.meas.comp (view_cont _ _ _ _).measurable).mul
      (f.meas.comp (view_cont _ _ _ _).measurable)
  pos U := prod_nonneg fun _ _ => mul_nonneg (f.pos _) (f.pos _)
  hi U := prod_le_one (fun _ _ => mul_nonneg (f.pos _) (f.pos _))
    (fun _ _ => mul_le_one₀ (f.hi _) (f.pos _) (f.hi _))

lemma dominated (f : Probe) : ∀ U, (expand r d 1 f).f U ≤ f.f U := by
  intro U
  have e : view r 0 false d U = U := by
    funext a
    have p : atRow r 0 false d a.1 a.2 = a.1 := by
      funext i
      simp [atRow]
    simp [view,p]
  simp only [expand,prod_range_one,e]
  exact mul_le_of_le_one_right (f.pos _) (f.hi _)

end Chart

end Bridge

end
end YMCS.Torus
