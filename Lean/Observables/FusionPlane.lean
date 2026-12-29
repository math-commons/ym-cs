import FusionEnlarge

/-!
# Pass a saturated local product from a single cube to the plane
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

open Five.Exterior.LimitRank
open BoxControl (small)
variable {μ z : ℝ} {E : ℕ → ℝ}

lemma compare_norm {x : ℝ} {P Q : ℂ} (p : 0 < x) {B : ℝ} (i : dist P Q ≤ B*x⁻¹) :
    dist (x*‖P‖) (x*‖Q‖) ≤ B := by
  rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_pos p]
  exact (mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans
    ((dist_eq_norm _ _).symm.le.trans i)) p.le).trans_eq (by field_simp)

theorem Seed.plane (h : Seed U l A n D) (s : Scalar l r) (o : 0 < n) :
    Tendsto (fun i => D i * ‖InfiniteBox.plane l (A i)‖) U (𝓝 1) := by
  obtain ⟨B,L,b,_,v⟩ := uniform s o
  obtain ⟨_,_,_,_,f,_⟩ := s
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  have g := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul B
  rw [mul_zero] at g
  obtain ⟨k,z⟩ := (g.eventually (gt_mem_nhds (half_pos e))).exists
  filter_upwards [h.ready,Metric.tendsto_nhds.mp (h.large f o (b k)) _ (half_pos e)] with i a t
  obtain ⟨y,q,p,c⟩ := a
  have u := compare_norm p (v y q (inv_pos.mpr p).le c k)
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add (u.trans_lt z) t).trans_eq (add_halves _))

/-- Large values in one small cube, together with saturation of the reflected octet
bound, force genuine dependence of plane correlations on the mark positions. -/
theorem Seed.active [U.NeBot] (h : Seed U l A n D) (s : Scalar l r) (o : 0 < n)
    (t : Tendsto D U (𝓝 0)) (p : Fin m → Label) (y : ∀ᶠ i in U, (A i).labels = p) :
    Survives l := by
  by_contra v
  have c : Elementary.Constant l := (Elementary.constant_iff s).mpr v
  have z := t.mul_const ‖InfiniteBox.plane l ⟨p,Elementary.row m⟩‖
  rw [zero_mul] at z
  have a : Tendsto (fun i => D i * ‖InfiniteBox.plane l (A i)‖) U (𝓝 0) := by
    apply z.congr'
    filter_upwards [h.ready,y] with i g j
    have d := c.equal (A i).labels g.1.1 (Elementary.row_inj m)
    rw [← j]
    exact congrArg (fun x : ℂ => D i * ‖x‖) d.symm
  exact zero_ne_one (tendsto_nhds_unique a (h.plane s o))

#print axioms compare_norm
#print axioms Seed.plane
#print axioms Seed.active

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion
