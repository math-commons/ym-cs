import StripSpectator
/-!
# The whole complementary history has reflected norm bounded by one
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

abbrev History (N : Shape) := List (Layer N 2)
def behind (r : ℕ) (L : History N) := ∀ F ∈ L, r+1 ≤ (F.atSite 2).val

variable {L : History (rect a b r s)}

theorem back_list (h : behind r L) :
    ∃ (g : Port a b s → ℂ) (A B : History (rect a b s s)), Continuous g ∧
      (∀ U, conj (g (back (N:=rect a b r s) (LengthChange.count a b r s) U)) = Layer.eval L U) ∧
      (∀ U, g (early (N:=rect a b s s) (LengthChange.count a b s s) U) = Layer.eval A U) ∧
      (∀ U, conj (g (late (N:=rect a b s s) (LengthChange.count a b s s) U)) = Layer.eval B U) := by
  induction L with
  | nil => exact ⟨fun _ => 1,[],[],continuous_const,by simp,by simp,by simp⟩
  | cons F L ih =>
    obtain ⟨g,A,B,c,x,y,z⟩ := single_layer F (h F List.mem_cons_self)
    obtain ⟨g',A',B',c',x',y',z'⟩ := ih (fun f p => h f (List.mem_cons_of_mem _ p))
    refine ⟨fun U => g U * g' U,A::A',B::B',c.mul c',?_,?_,?_⟩
    · intro U
      exact (map_mul _ _ _).trans (congrArg₂ (· * ·) (x U) (x' U))
    · exact fun U => congrArg₂ (· * ·) (y U) (y' U)
    exact fun U => (map_mul _ _ _).trans (congrArg₂ (· * ·) (z U) (z' U))

theorem back_test (d : EvenBox (rect a b s s)) (β : ℝ) (l : ℕ) (h : behind r L) :
    ∃ g : Port a b s → ℂ, Continuous g ∧
      (∀ U, conj (g (back (N:=rect a b r s) (LengthChange.count a b r s) U)) = Layer.eval L U) ∧
      LengthChange.square (LengthChange.count a b s s) β l g ≤ 1 := by
  obtain ⟨g,A,B,c,x,y,z⟩ := back_list h
  refine ⟨g,c,x,?_⟩
  rw [LengthChange.square]
  have f (U : Torus.Field (rect a b s s)) :
      g (early (N:=rect a b s s) (LengthChange.count a b s s) U) *
        conj (g (late (N:=rect a b s s) (LengthChange.count a b s s) U)) =
      Layer.eval (A++B) U := by rw [y,z,Layer.append]
  simp_rw [f]
  exact (Complex.re_le_norm _).trans (Layer.expectation_bound d _ _ _)

lemma square_nn (v : 0 ≤ β) (l : ℕ) {f : Port a b r → ℂ} (c : Continuous f) :
    0 ≤ LengthChange.square (LengthChange.count a b r r) β l f := by
  have u : LengthChange.square (LengthChange.count a b r r) β l (fun _ => 1) = 1 := by
    have t := Seam.one (rect a b r r) l v
    rw [Seam.plain] at t
    simpa only [LengthChange.square,map_one,mul_one,ContinuousMap.one_apply,Complex.ofReal_one,
      Complex.one_re] using congrArg Complex.re t
  have h := (sq_nonneg _).trans (schwarz v l c (s:=r) (g:=fun _ => 1) continuous_const)
  erw [u,mul_one] at h
  exact nonneg_of_mul_nonneg_left h (weight_pos v ..)

#print axioms back_list
#print axioms back_test
#print axioms square_nn

end YMCS.Marked.FiniteLevel.Flow.Strips
