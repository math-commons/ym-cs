import LocalChange

/-!
# Control all three period changes without discarding the phase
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

variable {D : ℝ} {m₀ K₀ : ℕ}

lemma rename_local (p : ∀ d, Local r d f) (P : Rigid.Order) (d : Axis) :
    Local r d (Corner.rename P f) := by
  have a := (p (P.symm d)).rename P
  rwa [P.apply_symm_apply] at a

lemma atBox_turn (w : Continuous f) (β : ℝ) (l x y t : ℕ) :
    atBox β l f x y t = atBox β l (rename cyc f) t x y := by
  have a : dim t x y = dim y t x ∘ cyc := by funext i;fin_cases i <;> rfl
  rw [atBox,atBox,signed,signed,a,same_expectation (axis_law (N:=dim y t x) cyc)
    (fun U => density_cycle U β l) _ (w.comp input_cont)]
  simp only [Function.comp_apply,input_turn,rename]
  rfl

def cubeRead (β : ℝ) (l : ℕ) (f : Input → ℂ) (t : ℕ) := atBox β l f t t t

theorem compare_cube (g : Thermodynamic β l m μ) (p : ∀ d, Local r d f)
    (w : Continuous f) (v : 2 ≤ K₀) :
    ∃ D > (0:ℝ), ∀ᶠ t in atTop, ∀ x ∈ Set.Icc (2*t) (K₀*t), ∀ y ∈ Set.Icc (2*t) (K₀*t),
      ∀ s ∈ Set.Icc (2*t) (K₀*t),
        dist (atBox β l f x y s) (cubeRead β l f (2*t)) ≤ D * rate μ ^ t := by
  have k : 1 ≤ K₀ := by omega
  obtain ⟨A,a,u⟩ := local_short g p w k
  have d := rename_cont w cyc
  have y := rename_local p cyc
  obtain ⟨B,b,z⟩ := local_short g y d k
  obtain ⟨C,c,h⟩ := local_short g (rename_local y cyc) (rename_cont d cyc) k
  refine ⟨A+B+C,by positivity,?_⟩
  filter_upwards [u,z,h] with t u z h
  intro i e j r s q
  have l := Set.Icc_subset_Icc (by omega : t ≤ 2*t) (le_refl (K₀*t))
  have m := l (show 2*t ∈ Set.Icc (2*t) (K₀*t) from ⟨le_rfl,Nat.mul_le_mul_right _ v⟩)
  have w₁ := u i (l e) j (l r) s q
  have w₂ := z (2*t) m i (l e) j r
  have w₃ := h (2*t) m (2*t) m i e
  rw [← atBox_turn w,← atBox_turn w] at w₂
  rw [← atBox_turn d,← atBox_turn d,← atBox_turn w,← atBox_turn w] at w₃
  rw [add_mul,add_mul]
  exact (dist_triangle _ _ _).trans (add_le_add ((dist_triangle _ _ _).trans
    (add_le_add w₁ w₂)) w₃)

#print axioms rename_local
#print axioms atBox_turn
#print axioms compare_cube

end YMCS.Marked.Corner
