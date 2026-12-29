import TimeJetField

/-!
# Exponentiated log differences obey an exact ratio recursion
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

def diffs (A : ι → ℝ) (B : ι → ℕ → ℝ) : ℕ → ι → ℕ → ℝ
  | 0 => B
  | n+1 => delta A (diffs A B n)

def signs (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | n+1 => negD (signs f n)

def raised (A : ι → ℝ) (B : ι → ℕ → ℝ) (n : ℕ) (i : ι) (m : ℕ) :=
  exp (A i^n * diffs A B n i m)

def ratio (A : ι → ℝ) (B : ι → ℕ → ℝ) (n : ℕ) (i : ι) (m : ℕ) :=
  (raised A B n i m - 1) / A i^n

lemma divide (a : Fine A l) (B : ι → ℕ → ℝ) (n : ℕ) (i : ι) (m : ℕ) :
    raised A B (n+1) i m = raised A B n i m / raised A B n i (m+1) := by
  simp only [raised,diffs,delta,down,← exp_sub,pow_succ]
  have v := a.1 i
  congr 1
  field_simp

lemma first (a : Fine A l) (B : ι → ℕ → ℝ) (i : ι) (m : ℕ) :
    delta A (fun i j => exp (B i j)) i m * (exp (B i (m+1)))⁻¹ = ratio A B 1 i m := by
  rw [ratio,divide a _ 0]
  simp only [delta,down,raised,diffs,pow_zero,one_mul,pow_one]
  have v := a.1 i
  field_simp

lemma successor (a : Fine A l) (B : ι → ℕ → ℝ) (n : ℕ) (i : ι) (m : ℕ) :
    delta A (ratio A B n) i m * (raised A B n i (m+1))⁻¹ = ratio A B (n+1) i m := by
  simp only [delta,down,ratio,divide a B n]
  have v := a.1 i
  have z : 0 < raised A B n i (m+1) := exp_pos _
  rw [pow_succ]
  field_simp
  ring

lemma together (a : Fine A l) (B : ι → ℕ → ℝ) (n : ℕ) (i : ι) (m : ℕ) :
    1 + A i^n * ratio A B n i m = raised A B n i m := by
  have v := a.1 i
  rw [ratio,mul_div_cancel₀ _ (by positivity),add_sub_cancel]

#print axioms divide
#print axioms first
#print axioms successor
#print axioms together

end YMCS.Marked.Stress.Time
