import SheetFill
/-!
# A nonempty maximizing pattern can be replaced by one with at least half the site count
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

lemma enough (i : Axis) (s : Pattern N)
    (h : ∀ z, fullLayer i s z ∨ fullLayer i s (z+1)) :
    Fintype.card (Site N) ≤ 2 * count s := by
  let f := fun x : Site N => (s (x,i)).toNat
  have a (x : Site N) : 1 ≤ f x + f (Torus.step x i) := by
    rcases h (x i) with u | u
    · have h₁ := u x
      simp only [layer,Function.update_eq_self] at h₁
      simp [f,h₁]
    · have h₁ := u (Torus.step x i)
      rw [layer,show x i+1=Torus.step x i i by simp [Torus.step],
        Function.update_eq_self] at h₁
      simp [f,h₁]
  have v : ∑ x, f (Torus.step x i) = ∑ x, f x :=
    Equiv.sum_comp (Equiv.addRight (Pi.single i 1)) f
  have u : ∑ x, f x ≤ count s := by
    rw [count,Fintype.sum_prod_type]
    exact sum_le_sum fun x _ => single_le_sum (f:=fun j => (s (x,j)).toNat)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
  have t := sum_le_sum (s:=univ) fun x _ => a x
  rw [sum_add_distrib,v,sum_const,card_univ,smul_eq_mul,mul_one] at t
  omega

theorem dense {Q : Pattern N → Prop} (l : EvenBox N) (g : ClosedCopies Q)
    {s : Pattern N} (r : Q s) {e : Place N} (a : s e = true) :
    ∃ t, Q t ∧ Fintype.card (Site N) ≤ 2 * count t := by
  obtain ⟨x,i⟩ := e
  obtain ⟨v,w,u⟩ := fill_layer l g r a
  obtain ⟨t,p,h⟩ := fill_pair l g w u
  exact ⟨t,p,enough i t h⟩

theorem reduce_dense (l : EvenBox N) (β : ℝ) (k : ℤ) {a : ℝ → ℝ} (ha : Continuous a)
    (lo : ∀ x, 0 ≤ a x)
    (h : ∀ t : Pattern N, Fintype.card (Site N) ≤ 2 * count t → score β k true a t ≤ ‖Z N β k‖)
    (s : Pattern N) : score β k true a s ≤ ‖Z N β k‖ := by
  obtain ⟨t,m,_⟩ := least_max (score (N:=N) β k true a)
  by_cases u : ∃ e, t e = true
  · obtain ⟨e,q⟩ := u
    obtain ⟨v,f,g⟩ := dense (Q:=Maximal (score β k true a)) l
      (fun c _ p => copy_max c ha lo p) m q
    exact (f s).trans (h v g)
  · have p : t = fun _ => false := by funext e; exact Bool.eq_false_iff.mpr (fun w => u ⟨e,w⟩)
    simpa only [p,empty_score] using m s

end SiteCut

#print axioms SiteCut.enough
#print axioms SiteCut.dense
#print axioms SiteCut.reduce_dense

end FiveBox
end YMCS.Marked.FiniteLevel
