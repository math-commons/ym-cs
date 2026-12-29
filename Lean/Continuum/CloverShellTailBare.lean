import CloverShellTailAccuracy
/-! Recover each uncentered one-point expectation with superpolynomial precision. This also controls subtraction in physical units. -/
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

def meanOn (H : Reading) (q : Mesh 1) (P : Label) (y : Site q.sides) :=
  H q (fun U => Y (beta 1 q.a) U y P)

lemma Resolves.raw {H : Reading} (u : Resolves Q G k H)
    (w : L ∈ sizes) (x : Tendsto Q G (approach thermalNode L))
    (P : ι → Label) (y : ∀ i, Site (Q i).sides) :
    Rapid Q G (fun i => target (beta 1 (Q i).a) k (P i) (y i) - meanOn H (Q i) (P i) (y i)) := by
  obtain ⟨C,_,t⟩ := signed_centers k w
  have v := ((spacing L).comp x).mul_const C
  rw [zero_mul] at v
  refine u (fun i U => Y (beta 1 (Q i).a) U (y i) (P i)) (fun _ => Y_continuous ..)
    1 16 (by norm_num) (Eventually.of_forall fun i U => ?_) ?_
  · rw [pow_one]
    exact bare_bound _ _ _ _
  filter_upwards [x.eventually t,v.eventually (gt_mem_nhds zero_lt_one)] with i z g
  rw [pow_one]
  exact (mul_le_mul_of_nonneg_left (z _ _) (Q i).pos.le).trans g.le

lemma Rapid.dimension {f : ι → ℂ} (h : Rapid Q G f) :
    Rapid Q G (fun i => f i / ((Q i).a:ℂ)^3) := by
  intro n
  filter_upwards [h (n+3)] with i b
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg (Q i).pos.le,
    div_le_iff₀ (pow_pos (Q i).pos _),← pow_add]
  exact b

end MarkFlow

end YMCS.Marked.Shell
end
