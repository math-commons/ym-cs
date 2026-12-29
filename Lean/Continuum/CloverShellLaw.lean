import CloverShellPaste
/-! Integrate out the surrounding regulator into an exact complex density on a fixed product of Haar spaces. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}
variable {J A : Set (Site N)} {C E : ℝ}
variable {ε : ℝ} {c : Fin n → Site N}
variable {l : Fin n} {b : Fin n → Site M} {w v' : Axis → ℤ}

def tileLaw (c : Fin n → Site N) (β : ℝ) (k : ℤ) (W : Tiles n) :=
  (∫ U, density β k (paste c W U) ∂prior N) / Z N β k

lemma law_cont (c : Fin n → Site N) (β : ℝ) (k : ℤ) :
    Continuous (tileLaw c β k) := by
  have h := continuous_parametric_integral_of_continuous (μ:=prior N)
    (f:=fun W U => density β k (paste c W U)) ((density_continuous β k).comp (paste_cont c))
    (isCompact_univ (X:=Field N))
  rw [Measure.restrict_univ] at h
  exact h.div_const _

theorem law_read (c : Fin n → Site N) (β : ℝ) (k : ℤ) (h : Continuous f)
    {Y : Tiles n → ℂ} (q : ∀ W U, f (paste c W U) = Y W) :
    expectation β k f = ∫ W, tileLaw c β k W * Y W ∂white n := by
  let G := fun U => density β k U * f U
  let P := fun z : Tiles n × Field N => paste c z.1 z.2
  have b : Continuous G := (density_continuous _ _).mul h
  have v : Integrable (fun z => G (P z)) ((white n).prod (prior N)) :=
    (b.comp (paste_cont c)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have t : AEStronglyMeasurable G (Measure.map P ((white n).prod (prior N))) :=
    b.aestronglyMeasurable
  have e : (∫ z, G (P z) ∂(white n).prod (prior N)) = ∫ U, G U ∂prior N := by
    rw [← integral_map (paste_law c).measurable.aemeasurable t,(paste_law c).map_eq]
  change (∫ U, G U ∂prior N) / _ = _
  rw [← e,integral_prod _ v,← integral_div]
  refine integral_congr_ae (.of_forall fun W => ?_)
  simp only [P,G,q,integral_mul_const,tileLaw,div_mul_eq_mul_div]

theorem normalized (c : Fin n → Site N) (p : 0 ≤ β) (k : ℤ) :
    (∫ W, tileLaw c β k W ∂white n) = 1 := by
  have h := law_read c β k (f:=fun _ => (1:ℂ)) continuous_const (Y:=fun _ => 1)
    (fun _ _ => rfl)
  simpa only [mul_one,avg_const (z_ne N k p)] using h.symm

end YMCS.Marked.Shell
end
