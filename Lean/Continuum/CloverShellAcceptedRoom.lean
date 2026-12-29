import CloverShellAcceptedExists
/-! Half of the parent rejection exponent absorbs all physical powers for a linearly growing number of block integrations. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}
variable {A : Channel N M} {t : ℝ} {u v : Field N → ℝ}
open Unpaired
variable {q : Mesh 1} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q R₂ : ι → Mesh 1}
variable {m₀ : ℕ+} {B C E K₀ σ D₀ V ρ : ℝ}
open Torus.ObservationGrid (Recipe)
variable {Z₁ Z₂ : ℂ} {j : ℕ} {s : Mesh 1}
variable {A₁ : Channel q.sides M} {A₂ : Channel s.sides M}
variable {T₁ : Field q.sides → ℂ} {T₂ : Field s.sides → ℂ}
variable {d : ℝ} {u₀ : Comparison.Budget}

def RoomFor (l : ℕ+) (ρ : ℝ) (o : Mesh 1) (n d : ℕ) :=
  d * (n:ℝ) * Real.log l.val ≤ Forest.rejectionRate l ρ * beta 1 o.a / 2

lemma RoomFor.mono {o : Mesh 1} {b : ℕ} (x : RoomFor l ρ o n b)
    (u : m ≤ n) (v : j ≤ b) : RoomFor l ρ o m j := by
  have y : 0 ≤ Real.log l.val := Real.log_nonneg (by exact_mod_cast l.pos)
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (Nat.cast_le.mpr v) (Nat.cast_le.mpr u) (Nat.cast_nonneg m)
      (Nat.cast_nonneg b)) y) x

lemma room_pay (l : ℕ+) (h : 0 < ρ) (j : ℕ) (L : Period) :
    ∀ᶠ o : Mesh 1 in approach thermalNode L, ∀ n q, Refines l n o q →
      RoomFor l ρ o n j →
      Real.exp (-(Forest.rejectionRate l ρ * beta 1 o.a)) ≤ o.a * q.a^j := by
  have y : 0 < Forest.rejectionRate l ρ := by unfold Forest.rejectionRate; positivity
  have x : Tendsto (id : Mesh 1 → Mesh 1) (approach thermalNode L)
      (approach thermalNode L) := tendsto_id
  filter_upwards [polynomial_margin x (mul_pos y (by norm_num : (0:ℝ) < 2)) 0 j]
    with o t n q b g
  have u := o.pos
  have w := pow_pos (show 0 < (l.val:ℝ) by positivity) n
  rw [b.spacing,← Real.le_log_iff_exp_le (by positivity : 0 < o.a * (o.a / l.val^n)^j),
    Real.log_mul u.ne' (by positivity),Real.log_pow,Real.log_div u.ne' w.ne',Real.log_pow]
  simp only [id_eq,Nat.cast_add,Nat.cast_one] at t
  have a : Forest.rejectionRate l ρ * beta 1 o.a / 2 = Forest.rejectionRate l ρ * 2 / o.a := by
    rw [beta]
    field_simp
    ring
  unfold RoomFor at g
  linarith only [a,g,t]

end MarkFlow

end YMCS.Marked.Shell
end
