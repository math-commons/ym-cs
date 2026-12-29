import LocalWrap

/-!
# A uniform bound on the square term of the length comparison
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart
open LengthChange (rect count Port)
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → WilsonSlice.Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

variable {u v w c i : ℕ} {d e : Axis} {f g : Input → ℂ}
open Sewing (Encodes)



open Real Cyclic
open Torus.Vacuum Torus.Vacuum.Comparison
variable {P : Rigid.Order} {o : Axis} {L K : Axis → ℕ}
variable {R U : Axis → ℕ}

open Five.Exterior.Counts (Thermodynamic)
variable {μ H B : ℝ} {x y z : ℕ}

open Clover (endRow endView end_cont mirrorField twice)
variable {X : Chart.Index}

lemma end_slide (h : (N d).val = n+1) (c : r ≤ n) (A : Field N) :
    endView n r d (input (slide (jump N r d) A)) = endView r r d (input A) := by
  funext x
  obtain ⟨a,i⟩ := x
  have b : input (slide (jump N r d) A) (endRow n r d a i,i) = input A (endRow r r d a i,i) :=
    congrArg A (Prod.ext (end_jump h c a i) rfl)
  simp only [endView,b]

lemma signed_pair (h : (N 2).val = n+1) (c : r ≤ n) (p : Local r 2 f)
    (w : Continuous f) (β : ℝ) (l : ℕ) :
    expectation β l (twice 2 (f ∘ input) (N:=N)) = signed β l N (together r 2 f) := by
  rw [← both_eq h c p]
  rw [same_expectation (slide_law (jump N r 2)) (fun U => density_slide _ U β l) _
    ((both_cont w n r).comp input_cont)]
  refine congrArg (expectation β (l:ℤ)) (funext fun A => ?_)
  simp only [Function.comp_apply,both,together,end_slide h c]
  rw [offset_slide]

theorem local_bound (g : Thermodynamic β l m μ) (p : ∀ d, Local r d f)
    (w : Continuous f) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ t in atTop, ∀ L : Axis → ℕ, (∀ i, t ≤ L i) →
      ‖signed β l (box L) f‖ ≤ D := by
  have y : Tendsto lengthOf atTop atTop :=
    tendsto_atTop_mono (fun i => by change i ≤ 2*(i+1);omega) tendsto_id
  obtain ⟨s,h,b⟩ := ((y.eventually g.restart).and (eventually_ge_atTop r)).exists
  let C := single β l (cell (lengthOf s)) (octet (cell s) 0 1 2 f) *
    exp (21*log (m+1:ℝ))
  refine ⟨max 1 C,one_pos.trans_le (le_max_left ..),?_⟩
  filter_upwards [eventually_ge_atTop (lengthOf s)] with t u
  intro L a
  have e := stable h (L:=L) (fun i => u.trans (a i)) w (fun d => (p d).widen b)
  rcases le_total ‖signed β l (box L) f‖ 1 with z|z
  · exact le_max_of_le_left z
  exact le_max_of_le_right ((le_self_pow₀ z (by decide : 8 ≠ 0)).trans e)

#print axioms end_slide
#print axioms signed_pair
#print axioms local_bound

end YMCS.Marked.Corner
