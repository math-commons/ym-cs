import TorusStressShortBound
/-! A sufficient estimate on only the selected right-hand window. A growing envelope is permitted. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

variable {q : Mesh 1} {Q : ι → Mesh 1} {T : ι → ℝ}
open Shell.LocalPhase Cyclic
variable {N : Shape} {β : ℝ}
variable {U H : Mesh 1 → ℝ}

theorem first_short (w : SmallMixed k L (chosen k)) (e : L ∈ sizes)
    (f : Replicas.Profile k P) (h : Regular P)
    (c : Tendsto (fun q => averageAt (contact q k) (endpoint k q))
      (approach thermalNode L) (𝓝 z)) :
    Tendsto (firstReal k) (approach thermalNode L)
      (𝓝 ((-2 * stress P L 1 - z)/(3*∏ i, L i))) :=
  (endpoint_data f h e).point e c (w.wedge_zero fun q => (chosen_agrees f h e).1 q |>.1)

theorem fixed_short (k : ℤ) (a : 0 < x) (b : 0 < y)
    (m : ∀ L ∈ sizes, SmallMixed k L (chosen k))
    (c : ∀ L ∈ sizes, ∃ z, Tendsto (fun q => averageAt (contact q k) (endpoint k q))
      (approach thermalNode L) (𝓝 z))
    (h : SeparatedProducts k) : FixedTorusLimit x k y := by
  refine (clover_criterion k a b).mpr ⟨?_,h⟩
  obtain ⟨P,w,f⟩ := actual k
  intro L e
  obtain ⟨z,d⟩ := c L e
  exact ⟨_,first_short (m L e) e f w d⟩

end YMCS.Marked.Stress
end
