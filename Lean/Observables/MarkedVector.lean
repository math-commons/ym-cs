import MarkedKernel

/-!
# The heat list realizes the kernel of the empty exterior in complex sequence space
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}

variable {ι : Type} [Fintype ι]
open scoped InnerProductSpace ENNReal
variable {E D : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

abbrev SeriesSpace := lp (fun _ : ℕ => ℂ) 2

open Stress (unitWeight heatMass unit_bounds heat_mass_sum)
variable {R Q : ℝ}

lemma series_mem (h : HeatList f W) (t : 0 < T) :
    Memℓp (fun i => (unitWeight W i ^ T : ℝ) : ℕ → ℂ) 2 := by
  apply memℓp_gen
  refine (heat_mass_sum h (add_pos t t)).summable.congr fun i => ?_
  rw [rpow_add_of_nonneg (unit_bounds h i).1 t.le t.le]
  simp [Complex.norm_real, abs_of_nonneg (rpow_nonneg (unit_bounds h i).1 T),sq]

def heatVector (h : HeatList f W) (t : 0 < T) : SeriesSpace :=
  ⟨_,series_mem h t⟩

lemma heatVector_apply (h : HeatList f W) (t : 0 < T) (i : ℕ) :
    heatVector h t i = (unitWeight W i ^ T : ℝ) := rfl

lemma heatVector_inner (h : HeatList f W) (t : 0 < T) (u : 0 < U) :
    ⟪heatVector h t,heatVector h u⟫_ℂ = (heatMass f W (T+U) : ℂ) := by
  refine (lp.hasSum_inner (𝕜:=ℂ) (heatVector h t) (heatVector h u)).unique ?_
  have z := Complex.hasSum_ofReal.mpr (heat_mass_sum h (add_pos t u))
  refine z.congr_fun fun i => ?_
  rw [RCLike.inner_apply,heatVector_apply,heatVector_apply,
    rpow_add_of_nonneg (unit_bounds h i).1 t.le u.le,
    Complex.ofReal_mul,Complex.conj_ofReal,mul_comm]

#print axioms series_mem
#print axioms heatVector_apply
#print axioms heatVector_inner

end YMCS.Marked.InfiniteBox.Cylinder
