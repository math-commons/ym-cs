import Stretch

open Finset
open scoped ComplexConjugate
namespace YMCS.Torus.Schur
open YMCS.TreeQuotient YMCS.FourierMinimum YMCS.Torus.Cells
noncomputable section
open scoped Classical
variable {M : Shape} {l : ℕ+}

variable {N P : Shape} {a b : ℕ+}
namespace Stretch

/-! Composition of the exact sums over characters. Each fine
character has one and only one intermediate output. -/

def push (s : Stretch a N M) (i : Axis) (f : Mode N → ℂ) (q : Mode M) : ℂ :=
  ∑ p with s.down p = q, amplitude a p i * conj (amplitude a p i) * f p

def vacuum (p : Mode M) := (IntervalSymbol.omega (momenta p))⁻¹

lemma fixed_push (a : ℕ+) (q : Mode M) (i : Axis) (f : Mode (fine a M) → ℂ) :
    (fixed a M).push i f q = terms a q i f := by
  simp only [push,fixed,terms,fiber,amplitude_eq]

lemma id_push (f : Mode M → ℂ) (i : Axis) (q : Mode M) : (id M).push i f q = f q := by
  simp [push,id,amplitude_one,sum_filter]

lemma nested (s : Stretch a N M) (t : Stretch b M P) (i : Axis)
    (f : Mode N → ℂ) (q : Mode P) :
    t.push i (s.push i f) q = (s.comp t).push i f q := by
  let B (p : Mode N) := amplitude (a*b) p i * conj (amplitude (a*b) p i) * f p
  change _ = ∑ p with t.down (s.down p) = q, B p
  rw [← sum_fiberwise_of_maps_to (g := s.down)
    (s := univ.filter fun p => t.down (s.down p) = q)
    (t := univ.filter fun p => t.down p = q)
    (fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩) B]
  refine sum_congr rfl fun r hr => ?_
  have e : ((univ.filter fun p => t.down (s.down p) = q).filter fun p => s.down p = r) =
      univ.filter (fun p => s.down p = r) := by
    ext p
    simp only [mem_filter,mem_univ,true_and]
    exact and_iff_right_of_imp fun h => by rw [h,(mem_filter.mp hr).2]
  rw [e,push,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  unfold B
  rw [← amp_mul s, (mem_filter.mp hp).2, map_mul]
  ring

lemma push_vacuum (s : Stretch a N M) (i : Axis) (q : Mode M) :
    s.push i vacuum q = Cells.bare a q i := by
  have e := s.shape
  subst N
  rw [eq_fixed s,fixed_push]
  rfl

lemma push_one (s : Stretch a N M) (i : Axis) (q : Mode M) :
    s.push i (fun _ => 1) q = noise a q i := by
  have e := s.shape
  subst N
  rw [eq_fixed s,fixed_push]
  rfl

lemma first_bare (q : Mode M) (i : Axis) : Cells.bare 1 q i = vacuum q :=
  (push_vacuum (id M) i q).symm.trans (id_push _ i q)

lemma first_noise (q : Mode M) (i : Axis) : noise 1 q i = 1 :=
  (push_one (id M) i q).symm.trans (id_push _ i q)

theorem vacuum_product (a b : ℕ+) (q : Mode M) (i : Axis) :
    terms b q i (fun r => Cells.bare a r i) = Cells.bare (a*b) q i := by
  have eq := nested (fixed a (fine b M)) (fixed b M) i vacuum q
  rw [push_vacuum,fixed_push] at eq
  simp_rw [show (fixed a (fine b M)).push i vacuum = fun r => Cells.bare a r i from
    funext (push_vacuum _ i)] at eq
  exact eq

theorem noise_product (a b : ℕ+) (q : Mode M) (i : Axis) :
    terms b q i (fun r => noise a r i) = noise (a*b) q i := by
  have eq := nested (fixed a (fine b M)) (fixed b M) i (fun _ => 1) q
  rw [push_one,fixed_push] at eq
  simp_rw [show (fixed a (fine b M)).push i (fun _ => 1) = fun r => noise a r i from
    funext (push_one _ i)] at eq
  exact eq

end Stretch

end
end YMCS.Torus.Schur
