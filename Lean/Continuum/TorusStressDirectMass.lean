import TorusStressRatio
/-! Ground-normalized moments of the original signed rectangle for every integer time count of at least two. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Torus.Bridge.Chart
variable {Q : ι → Mesh 1} {N M J K : ι → ℕ}
variable {n m j : ℕ}
open Real Five.Exterior
variable {X : ℕ → ℝ} {A : ι → ℝ} {B : ι → ℕ → ℝ} {Y : ι → ℕ → ℝ}

lemma TwoStep.top {F : ℕ → ℝ} (h : TwoStep F X) : 0 < X 0 := by
  by_contra! v
  have e : X = fun _ => 0 :=
    funext fun i => le_antisymm ((h.2.1 (Nat.zero_le i)).trans v) (h.1 i)
  have c := (h.2.2 2 le_rfl).tsum_eq
  rw [e] at c
  exact (exp_pos (F 2)).ne (by simpa using c)

lemma direct_list (k : ℤ) (q : Mesh 1) :
    TwoStep (fun n => leafLog (beta 1 q.a) k n (q.sides 0).val (q.sides 1).val)
      (direct k q) :=
  bare_valid k _ _ (beta_pos q).le

def rawMass (k : ℤ) (q : Mesh 1) (n : ℕ) :=
  ∑' i, unitWeight (direct k q) i ^ n

lemma normalize_sum {F : ℕ → ℝ} (h : TwoStep F X) (p : 2 ≤ n) :
    HasSum (fun i => unitWeight X i ^ n) (exp (F n) / X 0 ^ n) := by
  simpa only [unitWeight,div_pow] using (h.2.2 n p).div_const (X 0 ^ n)

lemma raw_identity (k : ℤ) (q : Mesh 1) (p : 2 ≤ n) :
    rawMass k q n =
      exp (leafLog (beta 1 q.a) k n (q.sides 0).val (q.sides 1).val)/(direct k q 0)^n :=
  (normalize_sum (direct_list k q) p).tsum_eq

lemma direct_bounds (k : ℤ) (q : Mesh 1) (i : ℕ) :
    0 ≤ unitWeight (direct k q) i ∧ unitWeight (direct k q) i ≤ 1 := by
  have h := direct_list k q
  exact ⟨div_nonneg (h.1 i) h.top.le,(div_le_one h.top).mpr (h.2.1 (Nat.zero_le i))⟩

end YMCS.Marked.Stress
end
