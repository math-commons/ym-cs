import SplitRecurring

/-!
# The split test characterizes prescribed thermal rank with a nonzero excitation
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead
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

def Prescribed (l d : ℕ) :=
  ∃ P z μ, Replicas.Profile l P ∧ 0 < μ ∧ Fast (Stress.rect P) z d (pref d) μ

lemma prescribed_of_ranked (q : Ranked l d α) : Prescribed l d := by
  obtain ⟨_,p,⟨P,z,f,h⟩,_⟩ := q
  exact ⟨P,z,_,f,half_pos p,h _ (half_pos p) (half_lt_self p)⟩

theorem late_split_budget (p : 2 ≤ d) (j : 1 ≤ J) (o : 129*(d:ℝ)/128 ≤ J^8)
    (v : Prescribed l d) (b : Survives l) :
    ∀ᶠ n in atTop, ∃ ε, SplitBudget l d n J ε := by
  obtain ⟨P,z,μ,f,u,a⟩ := v
  have i : 0 < d := by omega
  have y := (threshold_limit d (half_pos u)).const_mul (32*J^3)
  rw [mul_zero] at y
  filter_upwards [eventually_gt_atTop 0,late_split_pass f i u a b J,
    late_split_sides f i u a j,y.eventually (gt_mem_nhds zero_lt_one)] with n h w r t
  exact ⟨_,p,h,j,o,threshold_pos ..,t.le,w,r⟩

theorem split_iff (l : ℕ) (p : 2 ≤ d) (j : 1 ≤ J) (o : 129*(d:ℝ)/128 ≤ J^8) :
    (∃ n ε, SplitBudget l d n J ε) ↔ Prescribed l d ∧ Survives l := by
  constructor
  · rintro ⟨_,_,v⟩
    obtain ⟨⟨_,g⟩,b⟩ := v.nontrivial
    exact ⟨prescribed_of_ranked g,b⟩
  rintro ⟨h,b⟩
  exact (late_split_budget p j o h b).exists

theorem two_split_iff (l : ℕ) :
    (∃ n ε, SplitBudget l 2 n (9/8) ε) ↔ Prescribed l 2 ∧ Survives l :=
  split_iff l (by decide) (by norm_num) (by norm_num)

theorem two_split_constants : splitCharge (9/8) = 217/16 ∧
    32*(9/8:ℝ)^3*(1/46) ≤ 1 := by
  norm_num [splitCharge,splitFee]

#print axioms prescribed_of_ranked
#print axioms late_split_budget
#print axioms split_iff
#print axioms two_split_iff
#print axioms two_split_constants

end YMCS.Marked.InfiniteBox.FiniteRead
