import LoopMarkedOrigin

/-!
# The signed packet and its normalized averages obey the same global rotations
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
variable {r : ℝ} (hr : 0 < r)
variable {ι : Type} [Fintype ι]
open Cells Slice Slice.Continuation Comparison
open YMCS.MeanSeries YMCS.Ward.Path
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
variable {m H m₀ H₀ R K : ℝ} {s₀ s : Scale l m H}
    {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀} {W₀ : Comparison.Window l M}
    (mv : Move s₀ s R K t b ε δ E₀ E W₀)
variable {G : Field (fine l M) → ℂ} (adm : Slice.Admitted G)

theorem partition_act (hr : 0 < r) (g : SU) (f : (ι → T) → ℂ) :
    partition r (fun X => f (act g X)) = partition r f := by
  let e : (ι → T) ≃ᵐ (ι → T) := MeasurableEquiv.piCongrRight
    (fun _ => (Colour.adjoint g).toHomeomorph.toMeasurableEquiv)
  have b := YMCS.Conditioned.rotations (volume : Measure T) hr (fun _ : ι => Colour.adjoint g)
  let ν := product ι r
  have h : ν.map e = ν := b.map_eq
  have y := integral_map_equiv (μ:=ν) e f
  rw [h] at y
  exact y.symm

theorem response_act (hr : 0 < r) (g : SU) (D f : (ι → T) → ℂ)
    (e : ∀ X, D (act g X) = D X) :
    response r D (fun X => f (act g X)) = response r D f := by
  have h := partition_act hr g (fun X => TiltProduct.law (product ι r) D X * f X)
  simpa only [response,TiltProduct.law,e,partition,product] using h

include mv adm

theorem packet_act (W : CoreForm E t 0) (g : SU) (X : Modes l M) :
    signedPacket W G ε (δ/ε) (act g X) = signedPacket W G ε (δ/ε) X := by
  let g₀ : Frames M := fun _ => g
  have k := equal_distance l M g₀ (expPoint t 0) (displaced W ε X)
  rw [show rotate g₀ (expPoint t 0) = expPoint t 0 by
    unfold g₀
    rw [exp_zero,fixed_constant]] at k
  have a : Vacuum.distance l M (rotate (fun _ => g) (displaced W ε X)) (expPoint t 0) =
      Vacuum.distance l M (displaced W ε X) (expPoint t 0) := k
  have z : restoreGaussian (act g X) = restoreGaussian X := restore_pair g₀ X
  dsimp only [signedPacket,ratioWeight]
  rw [moved mv,adm.inv,a,rotated mv,haar_pair,z]

theorem exact_response (src : ExactSource s E t b ε δ G)
    (W : CoreForm E t 0) (g : SU) (f : Modes l M → ℂ) :
    response (δ/ε) (signedPacket W G ε (δ/ε)) (fun X => f (act g X)) =
      response (δ/ε) (signedPacket W G ε (δ/ε)) f :=
  response_act (div_pos (physical_disc src).2.1 (physical_disc src).1) g _ _ (packet_act mv adm W g)

#print axioms partition_act
#print axioms response_act
#print axioms packet_act
#print axioms exact_response
end YMCS.Torus.WilsonLoop.Marked.Ball

