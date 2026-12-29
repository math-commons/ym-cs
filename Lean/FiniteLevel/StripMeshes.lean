import StripCutSizes
/-!
# Physical limits of both reflected boxes and their common ambient mesh
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.FiniteLevel.Flow.Strips
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S R : Type} [Fintype I] [Fintype J] [Fintype S] [Fintype R]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}
open FiveBox FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
open Physical
variable {C D c δ : ℝ}
open Torus.ObservationGrid
variable {ι : Type} {lmt : Filter ι} {W M : ι → Shape} {b₀ : ι → ℝ} {L H K : Period}
variable {a₀ a₁ u v : ι → ℕ} {x : ℝ}

def replace (L : Period) (x : ℝ) : Period := Function.update L 2 x

lemma live (e : L ∈ sizes) (y : 0 < x) : replace L x ∈ sizes := by
  intro i
  by_cases h : i = 2
  · subst i; simpa [replace] using y
  simpa only [replace,Function.update_of_ne h] using e i

lemma count_limit (q : Tendsto b₀ lmt atTop) (y : 0 < x) :
    Tendsto (fun i => 4 / b₀ i * ((Physical.count (b₀ i) x).val:ℝ)) lmt (𝓝 x) :=
  (provide q (H:=fun _ => x) (fun _ => y)).spans 2

lemma legal_cut (q : Family lmt W b₀ L) (y : 0 < x) (t : x < L 2) :
    ∀ᶠ i in lmt, (Physical.count (b₀ i) x).val < (W i 2).val := by
  filter_upwards [q.good,(count_limit q.escapes y).eventually_lt (q.spans 2) t] with i u e
  have a := (mul_lt_mul_iff_right₀ (div_pos (by norm_num : (0:ℝ)<4) u.2.pos)).mp e
  exact_mod_cast a

lemma shorter (q : Family lmt W b₀ L) (y : 0 < x) :
    Family lmt (fun i => resize (W i) (depth (b₀ i) x) (depth (b₀ i) x)) b₀ (replace L x) := by
  refine ⟨live q.live y,q.escapes,?_,fun a => ?_⟩
  · filter_upwards [q.parity] with i d using clipped d (Nat.succ_pos _)
  by_cases h : a = 2
  · subst a
    simp only [replace,Function.update_self,LengthChange.count,lengths]
    exact count_limit q.escapes y
  simp only [replace,Function.update_of_ne h,transverse _ _ _ h]
  exact q.spans a

lemma longer (q : Family lmt W b₀ L) (y : 0 < x) (t : x < L 2) :
    Family lmt (fun i => resize (W i) (remainder (W i) (b₀ i) x) (remainder (W i) (b₀ i) x))
      b₀ (replace L (2*L 2-x)) := by
  have z := legal_cut q y t
  refine ⟨live q.live (by linarith),q.escapes,?_,fun a => ?_⟩
  · filter_upwards [q.parity,z] with i d f using clipped d (rest_size f).1
  by_cases h : a = 2
  · subst a
    rw [replace,Function.update_self]
    refine (((q.spans 2).const_mul 2).sub (count_limit q.escapes y)).congr' ?_
    filter_upwards [z] with i d
    have f := congrArg (Nat.cast (R:=ℝ)) (rest_size d).2
    push_cast at f
    linarith only [congrArg (fun x => 4 / b₀ i * x) f]
  simp only [replace,Function.update_of_ne h,transverse _ _ _ h]
  exact q.spans a

lemma ambient (q : Family lmt W b₀ L) (y : 0 < x) (t : x < L 2) :
    Family lmt (fun i => resize (W i) (depth (b₀ i) x) (remainder (W i) (b₀ i) x)) b₀ L := by
  have z := legal_cut q y t
  refine ⟨q.live,q.escapes,?_,fun a => (q.spans a).congr' ?_⟩
  · filter_upwards [q.parity,z] with i u e
    rwa [restores e]
  filter_upwards [z] with i d
  rw [restores d]

#print axioms count_limit
#print axioms legal_cut
#print axioms shorter
#print axioms longer
#print axioms ambient

end YMCS.Marked.FiniteLevel.Flow.Strips
