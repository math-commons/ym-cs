import CylinderEstimate

/-!
# Convergence at all real time periods from the integer anchors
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

variable {g : ℝ → ℂ}

theorem Anchors.converges (a : Anchors g μ C) (p : 0 < μ) :
    Tendsto g atTop (𝓝 (limUnder atTop g)) := by
  have t := (exp_fades p C).comp length_top
  have h : CauchySeq (fun n => g (length n)) := by
    refine Metric.cauchySeq_iff'.mpr ?_
    intro ε e
    obtain ⟨n,u,v⟩ := (a.and (t.eventually (gt_mem_nhds e))).exists
    refine ⟨n,fun j y => lt_of_le_of_lt (u _ ?_) v⟩
    unfold BoxControl.length
    gcongr
  obtain ⟨z,b⟩ := cauchySeq_tendsto_of_complete h
  have w : Tendsto g atTop (𝓝 z) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε e
    have i := half_pos e
    obtain ⟨n,u,v,r⟩ := (a.and ((t.eventually (gt_mem_nhds i)).and
      (Metric.tendsto_nhds.mp b _ i))).exists
    filter_upwards [eventually_ge_atTop (length n)] with x l
    exact (dist_triangle _ (g (length n)) _).trans_lt
      ((add_lt_add ((u x l).trans_lt v) r).trans_eq (add_halves _))
  rwa [w.limUnder_eq]

theorem Anchors.bound (a : Anchors g μ C) (p : 0 < μ) (b : 0 ≤ C) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop, dist (g T) (limUnder atTop g) ≤ K*exp (-μ*T) := by
  refine ⟨2*C*exp μ,by positivity,?_⟩
  have v : Tendsto (fun t : ℝ => ⌊3*t/2⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_id.const_mul_atTop
      (show (0:ℝ)<3 by norm_num)).atTop_div_const two_pos)
  filter_upwards [v.eventually a,eventually_gt_atTop 0] with t y r
  let n := ⌊3*t/2⌋₊
  change ∀ U, length n ≤ U → dist (g U) (g (length n)) ≤ C*exp (-μ*length n) at y
  have i : length n ≤ t := by
    unfold BoxControl.length n
    linarith only [Nat.floor_le (show 0 ≤ 3*t/2 by positivity)]
  have j : t-1 ≤ length n := by
    unfold BoxControl.length n
    linarith only [Nat.lt_floor_add_one (3*t/2)]
  have h := le_of_tendsto ((a.converges p).dist (tendsto_const_nhds (x:=g (length n))))
    ((eventually_ge_atTop (length n)).mono fun u l => y u l)
  rw [dist_comm] at h
  refine (dist_triangle _ (g (length n)) _).trans ((add_le_add (y t i) h).trans ?_)
  rw [← two_mul,← mul_assoc, mul_assoc (2*C),← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_left j p.le])) (by positivity)

#print axioms Anchors.converges
#print axioms Anchors.bound

end YMCS.Marked.InfiniteBox.Cylinder
