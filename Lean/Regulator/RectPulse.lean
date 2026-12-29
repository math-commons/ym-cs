import RectIsometry
import DoubleTrace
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
open YMCS.HighForm
variable (a : Rect M N)

lemma mode_sum {ι : Type} (f : ι → Space2 l N) (s : Finset ι) (j : Free l N) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  let L : Space2 l N →ₗ[ℝ] Colour.Triple :=
    { toFun := fun v => v j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact map_sum L f s

lemma axis_sum {ι : Type} (f : ι → Colour.Triple) (s : Finset ι) (j : Axis) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  let L : Colour.Triple →ₗ[ℝ] ℝ :=
    { toFun := fun v => v j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact map_sum L f s

lemma Rect.pulses (i : Free l N) (c : Axis) :
    a.diagonalMap l (pulse (a.slot i) c) =
      ∑ j ∈ Gibbs.Sheets.fiber a.slot i, pulse j c := by
  apply PiLp.ext
  intro j
  rw [mode_sum]
  change pulse (a.slot i) c (a.slot j) = _
  by_cases h : a.slot j = a.slot i
  · rw [sum_eq_single_of_mem j ((Gibbs.Sheets.in_fiber _ _).mpr h)]
    · simp [pulse,h]
    intro k _ n
    simp [pulse,n.symm]
  rw [sum_eq_zero]
  · simp [pulse,h]
  intro k hk
  have n : j ≠ k := by rintro rfl; exact h ((Gibbs.Sheets.in_fiber _ _).mp hk)
  simp [pulse,n]

lemma Rect.trace_bound (T : Space2 l M →ₗ[ℝ] Space2 l M)
    (Z : Space2 l N →ₗ[ℝ] Space2 l N)
    (same : ∀ i, |onAxis T (a.slot i) - onAxis Z i| ≤ ε) :
    |a.degree * axisTrace T - axisTrace Z| ≤ Fintype.card (Free l N) * ε := by
  obtain ⟨p,hp⟩ := a.modes l
  have z : ∑ i, onAxis T (a.slot i) = a.degree*axisTrace T := by
    simp only [← hp]
    rw [Equiv.sum_comp p (fun j => onAxis T j.1),Fintype.sum_prod_type]
    simp [axisTrace,mul_sum,nsmul_eq_mul,
      show Fintype.card (a.finer l).Sheets = a.degree from a.finer_degree l]
  have w := (abs_sum_le_sum_abs (fun i => onAxis T (a.slot i) - onAxis Z i) univ).trans
    (sum_le_sum (s := univ) (fun i _ => same i))
  rwa [sum_sub_distrib,z,sum_const,card_univ,nsmul_eq_mul] at w

end Repeated

end
end YMCS.Torus.Vacuum.Forest
