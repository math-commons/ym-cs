import CloverShellInteriorResolution
/-! The actual small-chart denominator is nonzero and agrees with the original zero-level partition to every relative algebraic order. -/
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
variable {rule : Protection}
open Torus.Vacuum.Slice

theorem chart_partition (r : Regime p₀ m₀ ρ) (f : FaceRange p₀ m₀ ρ)
    (tr : Tracing p₀ γ D P₀ H₀) (b : 0 < t) (a : 0 ≤ θ) (c : θ < 1)
    (w : L ∈ sizes) (x : Tendsto Q G (approach thermalNode L))
    (d : ∀ᶠ i in G, Divisible l θ (Q i)) (j : ℕ) :
    ∀ᶠ i in G, ∃ z : ∃ A, Available p₀ m₀ ρ θ (Q i) A,
      let F := beta 1 (parentAt l θ (Q i)).a
      let D := chartCapture l t F z.choose (density (beta 1 (Q i).a) 0)
      D ≠ 0 ∧ ‖1 - D / num (Q i) 0‖ ≤ (Q i).a^j := by
  have e := core_rapid core r f tr a c w x d (fun _ _ => 1) (fun _ => continuous_const)
    zero_lt_one (j:=0) (Eventually.of_forall fun _ _ => by simp)
  have y := parent_limit r.two a c w x d
  filter_upwards [available r tr a c w x d,y.eventually (entrance_approach l b w),
    e j,e 1,((spacing L).comp x).eventually (gt_mem_nhds zero_lt_one)] with i z h u v g
  obtain ⟨J,k⟩ := z.choose_spec.2
  obtain ⟨I,s⟩ := k.linked
  have m := (invariant_one (Q i).sides).insert (beta 1 (Q i).a) 0
  simp only [mul_one] at m
  have o := s.chart_capture r.base h m (Y:=density (beta 1 (Q i).a) 0) (fun _ _ => rfl)
  simp only [expectation_one,coreRead,dif_pos z,mul_one,o,pow_one] at u v
  refine ⟨z,?_,u⟩
  intro l₀
  rw [l₀,zero_div,sub_zero,norm_one] at v
  exact g.not_ge v

end MarkFlow

end YMCS.Marked.Shell
end
