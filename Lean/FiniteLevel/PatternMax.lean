import MarkBound
/-!
# Extremizers of the marked partition function are stable under copying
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

def EvenBox (N : Shape) : Prop := ∀ d, ∃ n, (N d).val = endIndex n + 1

def count (s : Pattern N) := ∑ e, (s e).toNat

def Maximal (q : Pattern N → ℝ) (s : Pattern N) := ∀ t, q t ≤ q s

lemma least_max (q : Pattern N → ℝ) :
    ∃ s, Maximal q s ∧ ∀ t, Maximal q t → count s ≤ count t := by
  obtain ⟨u,_,p⟩ := univ.exists_max_image q univ_nonempty
  let S := univ.filter (Maximal q)
  have h : ∀ t, t ∈ S ↔ Maximal q t := fun t => by simp [S]
  obtain ⟨s,m,d⟩ := S.exists_min_image count
    ⟨u,(h u).mpr (fun t => p t (mem_univ _))⟩
  exact ⟨s,(h s).mp m,fun t e => d t ((h t).mpr e)⟩

lemma stable {q : Pattern N → ℝ} {s t u : Pattern N}
    (m : Maximal q s) (v : 2 * q s ≤ q t + q u) : Maximal q t ∧ Maximal q u := by
  constructor <;> intro z <;> linarith only [m z,m t,m u,v]

theorem copy_max (c : Cut N) {β : ℝ} {k : ℤ} {p : Bool} {a : ℝ → ℝ}
    (ha : Continuous a) (lo : ∀ x, 0 ≤ a x) {s : Pattern N}
    (h : Maximal (score β k p a) s) :
    Maximal (score β k p a) (c.copy p false s) :=
  (stable h (c.pattern_bound β k p false ha lo (by simp) s)).1

namespace Cut
variable (c : Cut N)

lemma sum_reflect (p : Bool) (f : Place N → ℕ) :
    ∑ e, f (c.reflectMark p e) = ∑ e, f e :=
  Equiv.sum_comp (⟨_,_,c.reflectMark_twice p,c.reflectMark_twice p⟩ :
    Equiv.Perm (Place N)) f

lemma copy_add (p : Bool) (s : Pattern N) (e : Place N) :
    (c.copy p true s e).toNat + (c.copy p true (s ∘ c.reflectMark p) e).toNat =
      if c.zone true p e then 0 else (s e).toNat + (s (c.reflectMark p e)).toNat := by
  by_cases h : c.zone true p e
  · simp [copy,h]
  by_cases v : c.zone false p e <;>
    simp [copy,h,fold,v,reflectMark_twice,add_comm]

lemma drop_count {p : Bool} {s : Pattern N} {e : Place N} (r : s e = true)
    (h : c.zone true p e) :
    count (c.copy p true s) + count (c.copy p true (s ∘ c.reflectMark p)) < 2 * count s := by
  have a : 2 * count s = ∑ i, ((s i).toNat + (s (c.reflectMark p i)).toNat) := by
    rw [sum_add_distrib,c.sum_reflect p (fun x => (s x).toNat),two_mul,count]
  rw [a,count,count,← sum_add_distrib]
  refine sum_lt_sum (fun i _ => ?_) ⟨e,mem_univ _,?_⟩
  · rw [copy_add]; split <;> omega
  · simp [copy_add,h,r]
end Cut

end SiteCut

#print axioms SiteCut.least_max
#print axioms SiteCut.stable
#print axioms SiteCut.copy_max
#print axioms SiteCut.Cut.sum_reflect
#print axioms SiteCut.Cut.copy_add
#print axioms SiteCut.Cut.drop_count

end FiveBox
end YMCS.Marked.FiniteLevel
