import SignedFivePanelSum
/-! Polynomial panel counts giving any requested inverse power of the reference count. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {x : Fin n → Site N} {p : Fin n → Label} {S : Finset (Fin n)}

variable {i : Fin n} {X : Samples n} {z : ℂ}

variable {J J₀ : (Field N → ℂ) → ℂ} {y : Site N} {l : List (Fin n)}
variable {u₀ v₀ z₀ w₀ : ℂ} {C E ε : ℝ} {R R₁ : Selection}

variable {g₁ : ℝ → ℂ}

def panels (q : Mesh 1) (n j : ℕ) := q.ref.val ^ (4*n+j+4)
def recBill (C : ℝ) (n : ℕ) : ℝ := ((5:ℝ)^4)^n * (4*C+4)

lemma panel_pos (q : Mesh 1) (n j : ℕ) : 0 < panels q n j :=
  pow_pos q.ref.pos _

lemma panel_cast (q : Mesh 1) (n j : ℕ) : (panels q n j:ℝ) = scaleCount q ^ (4*n+j+4) := by
  rw [panels,Nat.cast_pow,scaleCount]

lemma physical_price (q : Mesh 1) (n : ℕ) :
    ‖microScale (beta 1 q.a)^n‖ ≤ ((5:ℝ)^4)^n * scaleCount q^(4*n) := by
  rw [norm_pow,microScale,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (cell_pos (cell_in q)).le,pow_mul,← mul_pow,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  refine (mul_le_of_le_one_left (by positivity) ?_).trans
    (pow_le_pow_left₀ (cell_pos (cell_in q)).le (cell_upper (cell_in q)) _)
  norm_num

lemma panel_cost (q : Mesh 1) (n j : ℕ) (C : ℝ) :
    ((5:ℝ)^4)^n * scaleCount q^(4*n) *
      (4*(C*scaleCount q^4) / panels q n j + 4 / scaleCount q ^ (4*n+j)) =
      recBill C n / scaleCount q ^ j := by
  rw [panel_cast,pow_add (scaleCount q) (4*n+j),pow_add (scaleCount q) (4*n)]
  have p₀ := count_positive q
  unfold recBill
  field_simp

theorem projection_cost (a : Tangent q (C * scaleCount q^4) f g)
    (y : WithinCell q g g₁ (4*n+j)) (p₀ : 0 ≤ C) :
    ‖microScale (beta 1 q.a)^n * (f (beta 1 q.a) - f (hubBeta q)) -
      microScale (beta 1 q.a)^n * finiteResponse q (panels q n j) g₁‖ ≤
      recBill C n / scaleCount q ^ j := by
  rw [← mul_sub,norm_mul]
  have u₁ := count_positive q
  exact (mul_le_mul (physical_price q n)
    (panel_sum a y (by positivity) (panel_pos q n j)) (norm_nonneg _) (by positivity)).trans_eq
    (panel_cost q n j C)

end YMCS.Marked.Shell.LocalPhase
end
