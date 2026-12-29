import GroundSign

/-!
# Finite-time error bounds for the two signed traces at the same time
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}

variable {Q : Period → ℝ} {r m j : ℕ} {q : Mesh 1}
variable {U : Spectrum (Stress.rect (relative P 1))} {W : Spectrum (Stress.rect Q)}
open Stencil
open MeasureTheory Torus.Rigid Cyclic
open Stress (leafLog bareList bare_valid)
variable {β : ℝ} {D : ℕ → ℝ} {N : Shape}

def sheet (k : ℤ) (q : Mesh 1) (n : ℕ) :=
  leafLog (beta 1 q.a) k n (q.sides 0).val (q.sides 1).val

def initial (k : ℤ) (q : Mesh 1) :=
  residual (sheet k q) (Stress.direct k q) (q.sides 2).val

def factorAt (q : Mesh 1) (n : ℕ) := ((q.sides 0).val:ℝ) / n

def comparison (k : ℤ) (q : Mesh 1) (n : ℕ) :=
  factorAt q n * (sheet k q n - sheet k (enlarged q) n / 9)

lemma sheet_list (k : ℤ) (q : Mesh 1) : Stress.TwoStep (sheet k q) (Stress.direct k q) :=
  Stress.direct_list k q

lemma factor_nn (q : Mesh 1) (n : ℕ) : 0 ≤ factorAt q n := by unfold factorAt; positivity

lemma comparison_nn (k : ℤ) (q : Mesh 1) (n : ℕ) : 0 ≤ comparison k q n := by
  have h : sheet k (enlarged q) n ≤ 9 * sheet k q n :=
    triple_space (Stencil.beta_pos q).le k n (q.counts 0) (q.counts 1)
  exact mul_nonneg (factor_nn q n) (by linarith only [h])

lemma comparison_eq (k : ℤ) (q : Mesh 1) (p : 0 < n) :
    comparison k q n - groundCost k q = factorAt q n *
      (residual (sheet k q) (Stress.direct k q) n -
        residual (sheet k (enlarged q)) (Stress.direct k (enlarged q)) n / 9) := by
  unfold comparison factorAt groundCost residual
  field_simp
  ring

theorem comparison_bounds (k : ℤ) (q : Mesh 1) (h : ((enlarged q).sides 2).val ≤ n) :
    groundCost k q - factorAt q n * (initial k (enlarged q) / 9) ≤ comparison k q n ∧
    comparison k q n ≤ groundCost k q + factorAt q n * initial k q := by
  have i := (q.counts 2)
  have j := (enlarged q).counts 2
  have u : (q.sides 2).val ≤ n :=
    (show (q.sides 2).val ≤ 3*(q.sides 2).val by omega).trans h
  have a := residual_anti (sheet_list k q) i u
  have b := residual_anti (sheet_list k (enlarged q)) j h
  have c := residual_nn (sheet_list k q) (i.trans u)
  have d := residual_nn (sheet_list k (enlarged q)) (j.trans h)
  have e := comparison_eq k q ((q.sides 2).pos.trans_le u)
  have t := factor_nn q n
  unfold initial
  exact ⟨by linarith only [e,mul_le_mul_of_nonneg_left b t,mul_nonneg t c],
    by linarith only [e,mul_le_mul_of_nonneg_left a t,mul_nonneg t d]⟩

#print axioms sheet_list
#print axioms factor_nn
#print axioms comparison_nn
#print axioms comparison_eq
#print axioms comparison_bounds

end YMCS.Five.Exterior.Slab.AlongTime
