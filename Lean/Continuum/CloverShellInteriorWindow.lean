import CloverShellInteriorThin
/-! Uniform exterior estimates hold eventually on approaching rectangles, and propagate towards the microscopic grid. -/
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
open Real
variable {P : ℝ}

def Light (p : Setup l τ k) (m₀ : ℕ+) (P F : ℝ) (M : Shape) :=
  Forest.Tall (2*m₀.val) M ∧ ∃ V : ℝ, Forest.count M ≤ V*F^3 ∧ Thin p m₀ P V F

lemma FaceRange.light (r : Regime p m₀ ρ) (z : FaceRange p m₀ ρ) (d : 0 < P) (w : L ∈ sizes) :
    ∀ᶠ o : Mesh 1 in approach thermalNode L, Light p m₀ P (beta 1 o.a) o.sides := by
  have x : Tendsto (id : Mesh 1 → Mesh 1) (approach thermalNode L)
      (approach thermalNode L) := tendsto_id
  obtain ⟨δ,j,y⟩ := floor_limit w x
  obtain ⟨V,g⟩ := exists_gt (boxRatio L)
  have b := large_beta (spacing L)
  filter_upwards [y,(ratio_limit x).eventually (gt_mem_nhds g),
    b.eventually (higher ((2*m₀.val:ℕ):ℝ) j),b.eventually (z.thin r d V)]
    with o i a t u
  exact ⟨fun k => by exact_mod_cast t.trans (i k),V,
    (div_le_iff₀ (pow_pos (beta_pos o) _)).mp a.le,u⟩

lemma fine_scale (l : ℕ+) (b : 1 < F) : F ≤ (l.val:ℝ)*F :=
  le_mul_of_one_le_left (zero_lt_one.trans b).le (by exact_mod_cast l.pos)

lemma Light.start (x : Light p m₀ P F M) : 1 < F := by
  obtain ⟨_,_,_,h⟩ := x
  exact h.1

lemma Light.back (x : Light p m₀ P F M) (hl : 2 ≤ l.val) :
    Light p m₀ P (l.val*F) (Torus.Cells.fine l M) := by
  obtain ⟨t,V,size,b,k⟩ := x
  have a := fine_scale l b
  refine ⟨fun i => (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
    (Forest.tall_prev hl t i),V,?_,b.trans_le a,fun S s => k S (a.trans s)⟩
  rw [Forest.count_dilation,mul_pow]
  exact (mul_le_mul_of_nonneg_left size (by positivity : (0:ℝ) ≤ (l.val:ℝ)^3)).trans_eq
    (by ring)

lemma Light.end_test (x : Light p m₀ P F M)
    (a : Forest.ForwardHistory l τ p.r₀ p.r₀ k n F W I J) :
    (Forest.exterior M (radius F)).rare W I (P*log F) := by
  obtain ⟨t,_,size,_,k⟩ := x
  exact k F le_rfl F le_rfl a t size

end MarkFlow

end YMCS.Marked.Shell
end
