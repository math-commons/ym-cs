import MarkedTrace

/-!
# Exact squared remainder after retaining finitely many thermal weights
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
open Stress (unitWeight heatMass unit_bounds heat_mass_sum)
variable {R Q : ℝ} {g : ℝ → ℂ}

def keep (d : ℕ) (v : SeriesSpace) : SeriesSpace :=
  ∑ i ∈ range d, lp.single 2 i (v i)

lemma keep_apply (v : SeriesSpace) {i : ℕ} (b : i < d) :
    keep d v i = v i := by
  rw [keep,lp.coeFn_sum,Finset.sum_apply,sum_eq_single_of_mem i (mem_range.mpr b)]
  · exact lp.single_apply_self ..
  intro k _ e
  exact lp.single_apply_ne 2 k _ e.symm

lemma keep_inner (u v : SeriesSpace) (d : ℕ) :
    ⟪u,keep d v⟫_ℂ = ∑ i ∈ range d, v i * conj (u i) := by
  rw [keep,inner_sum]
  exact sum_congr rfl fun _ _ => (lp.inner_single_right ..).trans (RCLike.inner_apply ..)

lemma keep_sq (v : SeriesSpace) (d : ℕ) :
    ‖v - keep d v‖^2 = ‖v‖^2 - (∑ i ∈ range d, ‖v i‖^2) := by
  have e : ⟪keep d v,keep d v⟫_ℂ = ⟪v,keep d v⟫_ℂ := by
    rw [keep_inner,keep_inner]
    exact sum_congr rfl fun i b => by rw [keep_apply v (mem_range.mp b)]
  rw [norm_sub_sq (𝕜:=ℂ),InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ) (keep d v),
    e,keep_inner,RCLike.re_to_complex,Complex.re_sum]
  simp only [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  ring

lemma heat_remainder (h : HeatList f W) (t : 0 < T) (d : ℕ) :
    ‖heatVector h t - keep d (heatVector h t)‖^2 =
      heatMass f W (T+T) - (∑ i ∈ range d, unitWeight W i ^ (T+T)) := by
  rw [keep_sq,InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),heatVector_inner,
    RCLike.re_to_complex,Complex.ofReal_re]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have a := (unit_bounds h i).1
  rw [heatVector_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs,sq,
    rpow_add_of_nonneg a t.le t.le]

#print axioms keep_apply
#print axioms keep_inner
#print axioms keep_sq
#print axioms heat_remainder

end YMCS.Marked.InfiniteBox.Cylinder
