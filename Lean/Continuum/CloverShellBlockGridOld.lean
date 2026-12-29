import CloverShellBlockGridEarly
/-! On a finer mesh, the old full shifted mean is eventually negligible at the microscopic rejection scale. -/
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

lemma old_power (h : 0 < n) (x : Tendsto Q G (approach thermalNode L))
    (e : ∀ᶠ i in G, (R₂ i).a ≤ (Q i).a) (C : ℝ) :
    ∀ᶠ i in G, ∀ b : ℝ, 0 ≤ b → (Q i).a^(3*n) * b ≤ C → (R₂ i).a^(4*n) * b ≤ 1 := by
  have v := (((spacing L).comp x).pow n).mul_const C
  rw [zero_pow h.ne',zero_mul] at v
  filter_upwards [e,v.eventually (gt_mem_nhds zero_lt_one)] with i w y b u z
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (R₂ i).pos.le w _) u).trans ?_
  rw [show 4*n = n + 3*n by omega,pow_add,mul_assoc]
  exact (mul_le_mul_of_nonneg_left z (pow_nonneg (Q i).pos.le _)).trans y.le

theorem old_means (k : ℤ) (w : L ∈ sizes) (h : 0 < n)
    (x : Tendsto Q G (approach thermalNode L)) (e : ∀ᶠ i in G, (R₂ i).a ≤ (Q i).a) :
    ∀ᶠ i in G, (R₂ i).a^4 * ‖(firstReal k (Q i) : ℂ)‖ ≤ 1 ∧
      ∀ (P : Fin n → Label) (o : Observation 1 n), o.grid = Q i →
        (R₂ i).a^(4*n) * ‖localRead k P o‖ ≤ 1 := by
  obtain ⟨C,_,a⟩ := diagonal_bound k w
  obtain ⟨B,_,b⟩ := all_local k w h
  filter_upwards [x.eventually a,x.eventually b,old_power one_pos x e C,
    old_power h x e B] with i t u d y
  constructor
  · rw [Complex.norm_real,Real.norm_eq_abs]
    exact d _ (abs_nonneg _) (by simpa [mul_comm] using t)
  intro P o m
  exact y _ (norm_nonneg _) (by simpa only [m] using u o m P)
end MarkFlow

end YMCS.Marked.Shell
end
