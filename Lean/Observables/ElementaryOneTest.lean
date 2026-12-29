import ElementaryBare

/-!
# One rank-one square and a fixed two-point test for a nontrivial clover theory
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

def OneTest (l n : ℕ) (ε : ℝ) :=
  0 < n ∧ 0 < ε ∧ ε ≤ 1/64 ∧
    Measured l n (FiniteRead.charge (51/50)*ε) (deficit l 1 n) ε

theorem OneTest.gives (v : OneTest l n ε) :
    Certified l (squareRate (unitSize n) ε) ∧ Survives l := by
  obtain ⟨Z,r,f⟩ := Stress.actual (l:ℤ)
  obtain ⟨q,p,b,g⟩ := v
  obtain ⟨h,w⟩ := g.pass (deficit_limit f one_pos q)
  have i : reduced (Stress.rect Z) 1 = Stress.rect Z := by
    funext x y z
    simp [reduced]
  have u : Five.Exterior.Slab.Reading.Start Z 1 n (51/50) ε :=
    ⟨by rw [i];exact r.trace,one_pos,q,by norm_num,by norm_num,p.le,b,
      by linarith only [b],h⟩
  have k := square_of_start u p
  rw [i] at k
  have c := k.certify r f
  refine ⟨c,w.survives c.2.1 ?_⟩
  intro P H a y
  exact (y.bound f a c.2.1 u).trans_eq (by ring)

theorem late_one_test (s : Scalar l 1) (b : Survives l) :
    ∀ᶠ n in atTop, ∃ ε, OneTest l n ε := by
  obtain ⟨P,z,d,μ,f,i,j,p,a⟩ := s
  have e : d = 1 := by omega
  subst d
  have t : Scalar l 1 := ⟨_,_,1,μ,f,i,le_rfl,p,a⟩
  filter_upwards [strict_small i p a,late_found t b p 1 (FiniteRead.charge (51/50)),
    eventually_gt_atTop 0,(threshold_limit 1 p).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1/64))] with n x y k h
  exact ⟨_,k,threshold_pos ..,h.le,y.measured (deficit_limit f i k) x⟩

theorem one_test_iff (l : ℕ) :
    (∃ n ε, OneTest l n ε) ↔ Scalar l 1 ∧ Survives l := by
  constructor
  · rintro ⟨n,e,v⟩
    obtain ⟨c,j⟩ := v.gives
    exact ⟨c.2.1,j⟩
  rintro ⟨s,h⟩
  exact (late_one_test s h).exists

#print axioms OneTest.gives
#print axioms late_one_test
#print axioms one_test_iff

end YMCS.Marked.InfiniteBox.Elementary
