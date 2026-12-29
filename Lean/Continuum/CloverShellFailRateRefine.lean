import CloverShellFailRateProducts
/-! Every original mesh has refinements through all depths with a legal nearest reference. Allow either choice at ties. -/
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

structure Refines (l : ℕ+) (n : ℕ) (q s : Mesh 1) : Prop where
  sides : s.sides = inputGrid l n q.sides
  spacing : s.a = q.a / (l.val:ℝ)^n

lemma nearest_ref (q : Mesh 1) (u : 0 < a) (h : a ≤ q.a) :
    ∃ b : ℕ+, 2 ≤ b.val ∧ |a*b.val - 1| ≤ a/2 := by
  have v : (2:ℝ) ≤ q.ref.val := by exact_mod_cast q.ref_count
  have t : (2:ℝ) ≤ 1/a+1/2 := by
    rw [← sub_le_iff_le_add,le_div_iff₀ u]
    linarith only [mul_le_mul_of_nonneg_left v q.pos.le,(abs_le.mp q.nearest).2,h]
  let b := ⌊1/a+1/2⌋₊
  have y : 2 ≤ b := Nat.le_floor (by push_cast; exact t)
  have w : (b:ℝ) ≤ 1/a+1/2 := Nat.floor_le (by linarith)
  have z : 1/a+1/2 < (b:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨⟨b,by omega⟩,y,?_⟩
  change |a*b - 1| ≤ a/2
  have g := mul_le_mul_of_nonneg_left w u.le
  have f := mul_lt_mul_of_pos_left z u
  rw [mul_add,mul_one_div_cancel u.ne'] at g f
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem refines_exist (l : ℕ+) (n : ℕ) (q : Mesh 1) : ∃ s, Refines l n q s := by
  have u := q.pos
  have b : (1:ℝ) ≤ (l.val:ℝ)^n := one_le_pow₀ (by exact_mod_cast l.pos)
  have v : 0 < q.a / (l.val:ℝ)^n := by positivity
  obtain ⟨r,h,t⟩ := nearest_ref q v (div_le_self u.le b)
  refine ⟨⟨_,v,inputGrid l n q.sides,?_,r,h,t⟩,rfl,rfl⟩
  intro i
  rw [input_size]
  exact (q.counts i).trans (Nat.le_mul_of_pos_left _ (by positivity))

end MarkFlow

end YMCS.Marked.Shell
end
