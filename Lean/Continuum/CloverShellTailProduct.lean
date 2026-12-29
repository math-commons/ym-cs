import CloverShellTailReplace
/-! Uniform pointwise power control remains true after recentering, even if the chosen regular rule is nonlinear. -/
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
lemma Resolves.block_size {H : Reading} (u : Resolves Q G k H)
    (w : L ∈ sizes) (x : Tendsto Q G (approach thermalNode L))
    (P : Fin n → Label) (y : ∀ i, Fin n → Site (Q i).sides) :
    ∀ᶠ i in G, ∀ U, (Q i).a^(4*n) * ‖blockWord H (Q i) P (y i) U‖ ≤ 17^n := by
  obtain ⟨C,_,e⟩ := signed_centers k w
  have m := ((spacing L).comp x).mul_const (C+1)
  rw [zero_mul] at m
  have b := eventually_all.mpr (fun j => (u.raw w x (fun _ => P j) (fun i => y i j)) 0)
  filter_upwards [b,x.eventually e,m.eventually (gt_mem_nhds zero_lt_one)] with i h g z U
  have a (j : Fin n) : (Q i).a^4 * ‖centeredOn H (Q i) (P j) (y i j) U‖ ≤ 17 := by
    apply slot_bound
    refine (mul_le_mul_of_nonneg_left ?_ (Q i).pos.le).trans z.le
    have r := h j
    rw [pow_zero,norm_sub_rev] at r
    exact (sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans r)).trans
      (by rw [add_comm];exact add_le_add (g _ _) le_rfl)
  have t := prod_le_prod (s:=univ) (fun j _ => mul_nonneg (pow_nonneg (Q i).pos.le 4)
    (norm_nonneg _)) (fun j _ => a j)
  simpa only [blockWord,norm_prod,prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fin,pow_mul] using t

end MarkFlow

end YMCS.Marked.Shell
end
