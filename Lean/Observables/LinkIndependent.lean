import LinkNoise

/-!
# Independence of functions that inspect disjoint sets of output links
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}

open GapContinuation
variable {n : ℕ} {X : Samples n} {P : Fin n → Label} {k : ℤ}
variable {l m : ℕ+} {h b F G τ V : ℝ} {D : ℝ → ℂ} {L : Period}
variable {M : Shape} {A : Locations n}

open Cross Cross.Gram Cross.Gram.Board Cross.Gram.Board.Mobile
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover renaming observed → outputLaw, fraction → windowFraction
open YMCS.Torus.Vacuum.Comparison
variable {a : ℝ} {N : Shape}

open Real
variable {I J : Laws M} {x y c R B E D₀ : ℝ}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.ObservationGrid YMCS.Depth
variable {p : Setup l τ k} {γ ξ d C W : ℝ} {j : ℕ}

open YMCS.Torus.Cells
variable {s : ℝ} {I₀ J₀ : Laws (Cells.fine l M)} {S : CapScheme l τ k}

open YMCS.Torus.Vacuum.Slice YMCS.Torus.Prediction Angular
open YMCS.Torus.Vacuum.Slice renaming normal → noiseNorm, normal_pos → noiseNorm_pos, kernel → noiseKernel
open ProbabilityTheory
open scoped ENNReal
variable {f g : Field M → ℂ} {U : Field (Cells.fine l M)}


def UsesLinks (T : Finset (Site M × Axis)) (f : Field M → ℂ) :=
  ∀ U V : Field M, (∀ e ∈ T, U e = V e) → f U = f V

lemma UsesLinks.meas {T : Finset (Site M × Axis)}
    (w : UsesLinks T f) (p : Continuous f) :
    ∃ F : (↥T → SU) → ℂ, Measurable F ∧ (fun U : Field M => F (fun i => U i)) = f := by
  let fill : (↥T → SU) → Field M := fun U i => if h : i ∈ T then U ⟨i,h⟩ else 1
  have m : Measurable fill := by
    refine measurable_pi_lambda _ ?_
    intro i
    by_cases h : i ∈ T
    · simp only [fill,dif_pos h]; exact measurable_pi_apply _
    simp only [fill,dif_neg h]; exact measurable_const
  refine ⟨f ∘ fill,p.measurable.comp m,funext fun U => w _ U ?_⟩
  intro i h
  simp only [fill,dif_pos h]

lemma link_independent {T R : Finset (Site M × Axis)} (s : ℝ)
    (w : UsesLinks T f) (v : UsesLinks R g) (p : Continuous f) (q : Continuous g)
    (d : Disjoint T R) : IndepFun f g (noiseLaw M s) := by
  letI := noise_prob s
  have i : iIndepFun (fun j (U : Field M) => U j) (noiseLaw M s) :=
    iIndepFun_pi (μ:=fun _ : Site M × Axis => linkNoise s) (X:=fun _ => id)
      (fun _ => aemeasurable_id)
  obtain ⟨F,a,b⟩ := w.meas p
  obtain ⟨G,c,h⟩ := v.meas q
  rw [← b,← h]
  exact (iIndepFun.indepFun_finset _ _ d i measurable_pi_apply).comp a c

lemma noise_factors {L : Fin n → Finset (Site M × Axis)} {F : Fin n → Field M → ℂ}
    (s : ℝ) (w : ∀ i, UsesLinks (L i) (F i)) (c : ∀ i, Continuous (F i))
    (d : ∀ i j, i ≠ j → Disjoint (L i) (L j)) (T : Finset (Fin n)) :
    (∫ V, ∏ i ∈ T, F i V ∂noiseLaw M s) = ∏ i ∈ T, ∫ V, F i V ∂noiseLaw M s := by
  letI := noise_field_prob M s
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T a ih =>
    let G := fun V => ∏ j ∈ T, F j V
    have z : UsesLinks (T.biUnion L) G := by
      intro U V e
      exact prod_congr rfl fun j u => w j _ _ fun b q => e b (mem_biUnion.mpr ⟨j,u,q⟩)
    have g : Continuous G := continuous_finsetProd _ fun j _ => c j
    have j : Disjoint (L i) (T.biUnion L) := by
      apply disjoint_left.mpr
      intro b x r
      obtain ⟨k,h,y⟩ := mem_biUnion.mp r
      exact disjoint_left.mp (d i k (by rintro rfl; contradiction)) x y
    simp_rw [prod_insert a]
    rw [← ih]
    exact (link_independent s (w i) z (c i) g j).integral_bilin
      ((c i).integrable_of_hasCompactSupport (.of_compactSpace _))
      (g.integrable_of_hasCompactSupport (.of_compactSpace _)) (ContinuousLinearMap.mul ℝ ℂ)

lemma average_factors {L : Fin n → Finset (Site M × Axis)} {F : Fin n → Field M → ℂ}
    (s : ℝ) (w : ∀ i, UsesLinks (L i) (F i)) (c : ∀ i, Continuous (F i))
    (d : ∀ i j, i ≠ j → Disjoint (L i) (L j)) (W : Field M) :
    averaged s (fun V => ∏ i, F i V) W = ∏ i, averaged s (F i) W := by
  have w' (i) : UsesLinks (L i) (fun V => F i (V*W)) := by
    intro U V k
    exact w i _ _ fun e j => by rw [Pi.mul_apply,Pi.mul_apply,k e j]
  exact noise_factors s w' (fun i => (c i).comp (continuous_id.mul continuous_const)) d univ

#print axioms UsesLinks.meas
#print axioms link_independent
#print axioms noise_factors
#print axioms average_factors

end YMCS.Marked.XJ.Match.Compatible
