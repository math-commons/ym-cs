import ReadOctet

/-!
# Every surviving excitation eventually beats the finite error threshold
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

theorem late_signal (s : Scalar l r) (b : Survives l) (d : ℕ) (J : ℝ) (p : 0 < μ) :
    ∀ᶠ n in atTop, Signal l n J (threshold d μ n) := by
  obtain ⟨x,h⟩ := (tests s).mp b
  have v := validPair x x
  have w := validPair (advance x 1) x
  obtain ⟨Y,g,y⟩ := octet_bound s v p d
  obtain ⟨X,k,z⟩ := octet_bound s w p d
  obtain ⟨ρ,_,q⟩ := infinite_words s
  have t := ((q _ v).1.dist (q _ w).1)
  have a := (y.add z).const_mul (charge J)
  rw [zero_add,mul_zero] at a
  filter_upwards [g,k,a.eventually_lt t (dist_pos.mpr h)] with n i j r
  refine ⟨x,Y n,X n,i,j,?_⟩
  rw [mul_assoc,add_mul]
  exact r

theorem late_pass (f : Replicas.Profile l Z₀) (p : 0 < d) (u : 0 < μ)
    (a : Fast (Stress.rect Z₀) z d (pref d) μ) (b : Survives l) (J : ℝ) :
    ∀ᶠ n in atTop, Pass l d n J (threshold d μ n) := by
  have s : Scalar l d := ⟨_,_,d,_,f,p,le_rfl,u,a⟩
  filter_upwards [strict_small p u a,late_signal s b d J u] with n x y
  exact pass_of_strict f p x y

theorem late_budget (s : Scalar l 1) (b : Survives l) :
    ∀ᶠ n in atTop, ∃ ε, Budget l n ε := by
  obtain ⟨P,z,d,μ,f,i,j,p,a⟩ := s
  have e : d = 1 := by omega
  subst d
  filter_upwards [late_pass f i p a b (51/50),eventually_gt_atTop 0,
    (threshold_limit 1 p).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/64))] with n y k h
  exact ⟨_,k,threshold_pos ..,h.le,y⟩

theorem budget_iff (l : ℕ) :
    (∃ n ε, Budget l n ε) ↔ Scalar l 1 ∧ Survives l := by
  constructor
  · rintro ⟨n,e,v⟩
    obtain ⟨c,j⟩ := v.nontrivial
    exact ⟨c.2.1,j⟩
  rintro ⟨s,h⟩
  exact (late_budget s h).exists

#print axioms late_signal
#print axioms late_pass
#print axioms late_budget
#print axioms budget_iff

end YMCS.Marked.InfiniteBox.FiniteRead
