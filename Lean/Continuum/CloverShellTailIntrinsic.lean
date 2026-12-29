import CloverShellTailProduct
/-! On each moving family of observations evaluate every centering constant and then the entire centered product on the restricted history. -/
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
variable {θ : ℝ} {o : Mesh 1}
variable {H₀ : ℕ} {P₀ : ℝ}
variable {p₀ : Setup l τ 0} {X : Samples n}

variable {O : ι → Observation 1 n}

def insideWord (H : Reading) (P : Fin n → Label) (o : Observation 1 n) :=
  H o.grid (blockWord H o.grid P o.node)

lemma Resolves.word {H : Reading} (u : Resolves (fun i => (O i).grid) G k H)
    (w : L ∈ sizes) (x : Tendsto (fun i => (O i).grid) G (approach thermalNode L))
    (h : 0 < n) (P : Fin n → Label) {z : ℂ} :
    Tendsto (fun i => localRead k P (O i)) G (𝓝 z) ↔
      Tendsto (fun i => insideWord H P (O i)) G (𝓝 z) := by
  let T := fun i => blockWord H (O i).grid P (O i).node
  have f := u.replace w x P
  refine (agree_limit f).symm.trans ?_
  apply agree_limit
  have t : ∀ i, Continuous (T i) := fun i =>
    continuous_finsetProd _ fun _ _ => ((Y_continuous _ _ _).sub continuous_const).div_const _
  have v := u.block_size w x P (fun i => (O i).node)
  have m := (spacing L).comp x
  have e := old_means k w h x (R₂:=fun i => (O i).grid) (Eventually.of_forall fun _ => le_rfl)
  have a : ∀ᶠ i in G, ‖expectation (beta 1 (O i).grid.a) k (T i) - localRead k P (O i)‖ < 1 :=
    f.norm.eventually (gt_mem_nhds (by simp))
  have b : ∀ᶠ i in G, (O i).grid.a ≤ 1/2 :=
    (m.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).mono fun _ s => s.le
  refine (u T t (4*n+1) (17^n) (by positivity) ?_ ?_).zero x
  · filter_upwards [v,b] with i d g U
    rw [pow_succ,mul_right_comm]
    exact (mul_le_of_le_one_right (mul_nonneg (pow_nonneg (O i).grid.pos.le _)
      (norm_nonneg _)) (by linarith)).trans (d U)
  filter_upwards [e,a,b] with i d g y
  have p := (O i).grid.pos
  have r := (sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans g.le))
  have s := mul_le_mul_of_nonneg_left r (pow_nonneg p.le (4*n))
  rw [mul_add,mul_one] at s
  have z := d.2 P (O i) rfl
  have l₁ : (O i).grid.a^(4*n) ≤ 1 := pow_le_one₀ p.le (by linarith)
  rw [pow_succ,mul_right_comm]
  have t₁ : (O i).grid.a^(4*n) * ‖expectation (beta 1 (O i).grid.a) k (T i)‖ ≤ 2 := by
    linarith only [s,z,l₁]
  exact (mul_le_mul_of_nonneg_right t₁ p.le).trans (by linarith)

end MarkFlow

end YMCS.Marked.Shell
end
