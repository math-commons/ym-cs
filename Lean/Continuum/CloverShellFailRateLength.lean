import CloverShellFailRateRefine
/-! Refining a moving torus preserves its lengths and thermal limit, even when the depth and reference choice vary. -/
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

lemma Refines.temp (h : Refines l n q s) :
    beta 1 s.a = beta 1 q.a * (l.val:ℝ)^n := by
  have := q.pos
  rw [beta,beta,h.spacing,mul_one,mul_one]
  field_simp

lemma Refines.same (h : Refines l n q s) : lengths s = lengths q := by
  ext i
  simp only [lengths,h.sides,h.spacing,input_size,Nat.cast_mul,Nat.cast_pow]
  field_simp

lemma Refines.finer {r : Mesh 1} (b : Refines l n q s) (c : Refines l m q r)
    (d : n ≤ m) : r.a ≤ s.a := by
  rw [b.spacing,c.spacing]
  exact div_le_div_of_nonneg_left q.pos.le (by positivity)
    (pow_le_pow_right₀ (by exact_mod_cast l.pos) d)

theorem refine_limit {d : ι → ℕ} (x : Tendsto Q G (approach thermalNode L))
    (b : ∀ᶠ i in G, Refines l (d i) (Q i) (R₂ i)) :
    Tendsto R₂ G (approach thermalNode L) := by
  have h : Tendsto (fun i => (R₂ i).a) G (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun i => (R₂ i).pos.le) ?_ ((spacing L).comp x)
    filter_upwards [b] with i a
    rw [a.spacing]
    exact div_le_self (Q i).pos.le (one_le_pow₀ (by exact_mod_cast l.pos))
  have v : Tendsto (fun i => lengths (R₂ i)) G (𝓝 L) :=
    (tendsto_comap_iff.mp x).snd_nhds.congr' (b.mono fun _ u => u.same.symm)
  exact tendsto_comap_iff.mpr (h.prodMk_nhds v)

end MarkFlow

end YMCS.Marked.Shell
end
