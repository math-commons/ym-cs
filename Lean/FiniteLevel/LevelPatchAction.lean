import LevelPatchSaving
/-!
# Pure descent and a bounded change in the real correction suffice on the larger chart
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}

open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step
open YMCS.Marked.FiniteLevel.Depth
variable {l : ℕ+} {B : Schedule} {s : Shape3} {N : Shape} {F : ℝ}
open MeasureTheory SiteCut.Positive
variable {M : Shape} {n : ℕ} {β y : ℝ} {S : Set (Field N)}

open YMCS.Contour Slice Cells Forest
open SiteCut (Place mark mark_cont)
open scoped ENNReal
namespace Patch
variable {u c p w : ℝ} {L : Finset (Place N)}


variable {I : Laws N} {q d γ : ℝ}

/-- The only analytic comparison is on a single product neighborhood.
D and B are the classical action and the subleading real log. -/
def Descent (S : Set (Field N)) (I : Laws N) (m : ℕ) (w β k q d : ℝ) :=
  ∃ D B : Field N → ℝ, ∀ e : Place N, ∃ L : Finset (Place N), L.card ≤ m ∧
    ∀ U ∈ S ∩ top e, 0 < ‖I.a U‖ →
      ‖I.a U‖ = exp (B U - β * D U) ∧ ∃ W : Field N,
        ∀ V : Field N, (∀ i ∉ L, V i = U i) →
          (∀ i ∈ L, defect (V i * (W i)⁻¹) ≤ w^2) →
          ‖I.a V‖ = exp (B V - β * D V) ∧ D V + q ≤ D U ∧ B U ≤ B V + d*k

theorem Descent.gain (u : Descent S I m w β k q d)
    (a : 0 ≤ β) (b : 0 ≤ d) (x : (k:ℝ) ≤ π*δ*β)
    (z : d*(π*δ) + 4*γ ≤ q) :
    Saves S I m w (exp (4*γ*β)) := by
  obtain ⟨D,B,h⟩ := u
  intro e
  obtain ⟨L,p,f⟩ := h e
  refine ⟨L,p,?_⟩
  intro U u v
  obtain ⟨t,W,g⟩ := f U u v
  refine ⟨W,?_⟩
  intro V j r
  obtain ⟨i,y,l⟩ := g V j r
  rw [t,i,← exp_add,Real.exp_le_exp]
  linarith only [l,mul_le_mul_of_nonneg_left y a,mul_le_mul_of_nonneg_left x b,
    mul_le_mul_of_nonneg_right z a]

theorem thin {p γ : ℝ} (h : 0 < p) (g : 0 < γ) :
    ∀ᶠ β : ℝ in atTop, 648*β^3 / (p * exp (4*γ*β)) ≤ exp (-(2*γ*β)) := by
  filter_upwards [SiteCut.Positive.space (show 0 < 648/p by positivity)
    (show 0 < 8*γ by positivity),eventually_gt_atTop (0:ℝ)] with β a b
  rw [div_mul_eq_div_div,div_le_iff₀ (exp_pos _),← Real.exp_add,
    show -(2*γ*β)+4*γ*β=β*(8*γ)/4 by ring]
  exact le_trans (by rw [← div_mul_eq_mul_div];apply mul_le_mul_of_nonneg_right _ (by positivity); linarith [show 0 ≤ 648/p by positivity]) a

end Patch

#print axioms Patch.Descent.gain
#print axioms Patch.thin

end YMCS.Level
