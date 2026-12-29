import ElementarySplitTest

/-!
# Necessity of the two-point criterion at prescribed split rank
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.Elementary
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
open YMCS.Five.Exterior.Slab YMCS.Five.Exterior.Slab.Reading
open Five.Exterior.LimitRank
variable {δ : ℝ}
variable {μ z : ℝ}

open YMCS.Five.Exterior.Slab.Band

open FiniteRead (charge deficit deficit_limit threshold threshold_limit threshold_pos strict_small
  square_of_start splitCharge LimitsAt countOn Prescribed)
variable {E₀ : Mesh 1 → ℝ}

theorem late_split_test (p : 2 ≤ d) (j : 1 ≤ J) (o : 129*(d:ℝ)/128 ≤ J^8)
    (v : Prescribed l d) (b : Survives l) :
    ∀ᶠ n in atTop, ∃ ε, SplitTest l d n J ε := by
  obtain ⟨P,z,μ,f,u,a⟩ := v
  have i : 0 < d := by omega
  have s : Scalar l d := ⟨_,_,d,μ,f,i,le_rfl,u,a⟩
  have y := (threshold_limit d (half_pos u)).const_mul (32*J^3)
  rw [mul_zero] at y
  filter_upwards [eventually_gt_atTop 0,FiniteRead.late_count i u a,
    late_found s b (half_pos u) d (splitCharge J),FiniteRead.late_split_sides f i u a j,
    y.eventually (gt_mem_nhds zero_lt_one)] with n h x w r t
  refine ⟨_,p,h,j,o,threshold_pos ..,t.le,w.measured (model_cost f d h) ?_,r⟩
  have h' : 0 < unitSize n := by unfold unitSize; positivity
  have j' : 2*unitSize n ∈ Set.Icc (unitSize n) (4*unitSize n) :=
    ⟨by linarith only [h'],by linarith only [h']⟩
  have z' := x _ ⟨le_rfl,j'.1⟩ _ j' _ j'
  exact (lt_of_le_of_lt (le_abs_self _) z').trans_le
    (by linarith only [sq_nonneg (threshold d (μ/2) n)])

theorem split_test_iff (l : ℕ) (p : 2 ≤ d) (j : 1 ≤ J) (o : 129*(d:ℝ)/128 ≤ J^8) :
    (∃ n ε, SplitTest l d n J ε) ↔ Prescribed l d ∧ Survives l := by
  constructor
  · rintro ⟨_,_,v⟩
    obtain ⟨⟨_,g⟩,b⟩ := v.gives
    exact ⟨FiniteRead.prescribed_of_ranked g,b⟩
  rintro ⟨h,b⟩
  exact (late_split_test p j o h b).exists

theorem two_test_iff (l : ℕ) :
    (∃ n ε, SplitTest l 2 n (9/8) ε) ↔ Prescribed l 2 ∧ Survives l :=
  split_test_iff l (by decide) (by norm_num) (by norm_num)

#print axioms late_split_test
#print axioms split_test_iff
#print axioms two_test_iff

end YMCS.Marked.InfiniteBox.Elementary
