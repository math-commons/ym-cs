import CloverShellAcceptedWords
/-! The comparison on divisible rectangles with independent nearest references recovers every original diagonal approach. -/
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

open Torus.Bridge.Chart
variable (S U E : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))

lemma aligned_rectangle (y : MultipleCounts S U E (radixStep l.val θ)) :
    Tendsto (rectangle S U E) (approach thermalNode L) (aligned l θ (rect_size S U E)) := by
  refine tendsto_inf.mpr ⟨rect_limit S U E (spacing L),tendsto_principal.mpr ?_⟩
  apply Eventually.of_forall
  intro q i
  have s : 1 ≤ S.len q := by have := S.big q;omega
  have t : 1 ≤ U.len q := by have := U.big q;omega
  have u : 1 ≤ E.len q := by have := E.big q;omega
  change radixStep l.val θ q ∣ (dim (S.len q) (U.len q) (E.len q) i).val
  fin_cases i <;> simp [dim,Torus.Bridge.Chart.length,max_eq_right s,max_eq_right t,max_eq_right u]
  all_goals first | exact y.1 q | exact y.2.1 q | exact y.2.2 q

def AlignedFirst (l : ℕ+) (θ : ℝ) (k : ℤ) :=
  ∀ L ∈ sizes, ∃ z : ℝ,
    Tendsto (fun q => (firstReal k q : ℂ)) (aligned l θ L) (𝓝 (z:ℂ))

theorem recover_first (g : 1 < l.val) (a : 0 ≤ θ) (c : θ < 1) (k : ℕ) :
    FirstEstimate k ↔ AlignedFirst l θ k := by
  constructor
  · intro h L w
    obtain ⟨z,t⟩ := h L w
    exact ⟨z,t.ofReal.mono_left inf_le_left⟩
  intro h
  obtain ⟨j,v⟩ := radix_scale g a c 3
  apply (sparse_iff k (j:=j) (M:=radixStep l.val θ) (fun L _ => v L)).mpr
  intro L w
  obtain ⟨z,x⟩ := h L w
  obtain ⟨y,t⟩ := h (fun _ => 1) (fun _ => one_pos)
  refine ⟨z-y,?_⟩
  intro S A E U V W b f u e
  have r := aligned_rectangle S A E u
  have s := aligned_rectangle U V W e
  rw [b] at r
  rw [f] at s
  rw [pair_eq,Complex.ofReal_sub]
  exact ((x.comp r).congr (f₂:=armResponse S A E k (diag 0))
    (fun q => first_real k (rectangle S A E q))).sub
      ((t.comp s).congr (fun q => first_real k (rectangle U V W q)))

end MarkFlow

end YMCS.Marked.Shell
end
