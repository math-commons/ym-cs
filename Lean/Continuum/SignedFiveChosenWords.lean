import SignedFiveChosenMeans
/-! Each factor is centered using the new signed law on the same torus. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


variable {n j : ℕ} {v u B C l c t : ℝ} {q : Mesh 1}
variable {x : Fin n → Site N} {A : Fin n → Field N → ℂ}
variable {J : (Field N → ℂ) → ℂ}

open MarkFlow Torus.Vacuum.Forest
variable {M : Shape} {o : ℕ+} {τ θ : ℝ}
variable {X : Comparison.Test N}

variable {R P : Selection}

theorem Reliable.words (p : Reliable k R) (h : L ∈ sizes) (w : 0 < n) (j : ℕ) :
    ∀ᶠ q in approach thermalNode L, ∀ o : Observation 1 n, o.grid = q → ∀ a : Fin n → Label,
      ‖chosenWord k R a o - localRead k a o‖ ≤ q.a^(j+1) := by
  obtain ⟨C,b,r⟩ := p.ready h w
  filter_upwards [r (j+1+4*n),wide_eventually h,(spacing L).eventually
    (gt_mem_nhds zero_lt_one),spare_power L (wordFactor n C) j] with q f g a d o e A
  subst q
  exact ((f o.node).word b a.le (filtered_div _ _ _) g A).trans d

theorem Reliable.first_zero (p : Reliable k R) (s : Reliable k P) (h : L ∈ sizes) :
    Tendsto (fun q => (chosenFirst k R P q:ℂ) - (firstReal k q:ℂ))
      (approach thermalNode L) (𝓝 0) := by
  apply squeeze_zero_norm' _ (spacing L)
  filter_upwards [p.first s h 0] with q a
  simpa only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,zero_add,pow_one] using a

theorem Reliable.word_zero (p : Reliable k R) {X : Samples n} (h : X.1 ∈ sizes)
    (w : 0 < n) (A : Fin n → Label) :
    Tendsto (fun o => chosenWord k R A o - localRead k A o)
      (approach fieldNode X) (𝓝 0) := by
  apply squeeze_zero_norm' _ ((spacing _).comp (grid_tends X))
  filter_upwards [(grid_tends X).eventually (p.words h w 0)] with o g
  simpa only [Function.comp_apply,zero_add,pow_one] using g o rfl A

end YMCS.Marked.Shell.LocalPhase
end
