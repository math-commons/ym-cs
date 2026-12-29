import TimeWeights

/-!
# The reflected heat kernel is dominated by the square of one derivative
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Marked.Stress.Time
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
open Torus.Bridge.Chart Real
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {t x y z u v a b : ℝ} {n m j r : ℕ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}
variable {A C : ι → ℝ} {N M J K : ι → ℕ} {Q : ι → Mesh 1}
variable {F G X : ℕ → ℝ} {B D Y : ι → ℕ → ℝ}
variable {I : Type} [Fintype I] {W : ℕ → ℂ} {c : I → ℝ} {s : I → ℕ}

structure Units (F X : ℕ → ℝ) : Prop where
  nn : ∀ i, 0 ≤ X i
  le : ∀ i, X i ≤ 1
  read : ∀ n, 2 ≤ n → HasSum (fun i => X i^n) (F n)

def factor (c : I → ℝ) (s : I → ℕ) (m : ℕ) (x : ℝ) := ∑ i, c i * x^(m+s i)

def kernel (F : ℕ → ℝ) (n : ℕ) (c : I → ℝ) (s : I → ℕ) :=
  ∑ i, ∑ k, c i*c k * F (n+s i+s k)

lemma Units.sum (e : Units F X) (h : Scheme c s a j) (i : 2 ≤ m) :
    HasSum (fun k => factor c s m (X k)) (step a F j m) := by
  rw [h F m]
  exact hasSum_sum (f:=fun u k => c u * X k^(m+s u)) fun u _ =>
    (e.read (m+s u) (by omega)).mul_left _

lemma Units.double (e : Units F X) (i : 2 ≤ m) (n : ℕ) (c : I → ℝ) (s : I → ℕ) :
    HasSum (fun k => X k^n * factor c s m (X k)^2)
      (kernel F n c (fun u => m+s u)) := by
  have y : HasSum (fun k => ∑ u, ∑ v, c u*c v * X k^(n+(m+s u)+(m+s v)))
      (kernel F n c (fun u => m+s u)) := by
    refine hasSum_sum (f:=fun u k => ∑ v, c u*c v * X k^(n+(m+s u)+(m+s v))) (fun u _ => ?_)
    exact hasSum_sum (f:=fun v k => c u*c v * X k^(n+(m+s u)+(m+s v))) fun v _ =>
      (e.read _ (by omega)).mul_left _
  refine y.congr_fun fun k => ?_
  rw [factor,sq,Finset.sum_mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [pow_add _ _ (m+s v),pow_add _ n (m+s u)]
  ring

theorem Units.control (e : Units F X) (h : Scheme c s a j) (p : 0 < a)
    (i : 2 ≤ m) (n : ℕ) :
    0 ≤ step a F j m ∧ kernel F n c (fun u => m+s u) ≤ step a F j m ^ 2 := by
  have y := e.sum h i
  have q (k) : 0 ≤ factor c s m (X k) := h.nn p (e.nn k) (e.le k) m
  have z (k) := le_hasSum y k (fun v _ => q v)
  refine ⟨(q 0).trans (z 0),?_⟩
  rw [sq]
  refine hasSum_le (fun k => ?_) (e.double i n c s) (y.mul_left _)
  exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (e.nn k) (e.le k))).trans
    (by rw [sq]; exact mul_le_mul_of_nonneg_right (z k) (q k))

#print axioms Units.sum
#print axioms Units.double
#print axioms Units.control

end YMCS.Marked.Stress.Time
