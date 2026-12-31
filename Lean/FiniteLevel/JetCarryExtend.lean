import JetCarryPrices
/-!
# Extending the conditional fields without affecting any later chart
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
lemma returns_one (p : Setup l τ k) : Reenters p.t p.c (1 : Field M) := by
  refine ⟨1,⟨0,?_,Continuation.exp_zero _⟩,1,?_⟩
  · simpa using p.room.live.le
  funext i
  simp [Torus.rotate]

lemma extend_centered (u : Runs p a Y β A i f b) (h : a ≤ β) (hb : 0 < b)
    (m : Measurable f) (v : GaugeFixed f) :
    ∃ g : Field M → ℂ, (Bounded g ∧ GaugeFixed g) ∧
      PricedField (2*b) g ∧ Runs p a Y β A i g b ∧ g 1 = 0 ∧
      ∀ U, Reenters p.t p.c U → g U = f U - f 1 := by
  let g := clipped (2*b) (center f)
  have y : GaugeFixed (center f) := fun t V => congrArg (· - f 1) (v t V)
  have t : 0 ≤ 2*b := by positivity
  obtain ⟨price,inv⟩ := clip_regular (m.sub (measurable_const (a:=f 1))) y t
  refine ⟨g,⟨⟨price.1,2*b,t,price.2⟩,inv⟩,price,u.agree (f 1) ?_,?_,fun U e =>
    center_flat (u.here h) v e⟩
  · rintro _ ⟨x,q,rfl⟩
    exact if_pos (center_bound (u.here h) x q)
  · simp [g,clipped,center,truncateAt]

lemma extend_raw (u : Runs p a Y β A i f b) (h : a ≤ β) (hb : 0 < b)
    (m : Measurable f) (v : GaugeFixed f) :
    ∃ g : Field M → ℂ, (Bounded g ∧ GaugeFixed g) ∧
      PricedField (2*b) (center g) ∧ Runs p a Y β A i g b ∧
      ∀ U, Reenters p.t p.c U → g U = f U := by
  obtain ⟨g,⟨_,inv⟩,price,paid,zero,exactly⟩ := extend_centered u h hb m v
  let v' := fun U => g U + f 1
  have eq : center v' = g := by funext U; simp [center,v',zero]
  refine ⟨v',⟨⟨price.1.add measurable_const,2*b+‖f 1‖,by positivity,
    fun U => (norm_add_le _ _).trans (add_le_add (price.2 U) le_rfl)⟩,
    fun t V => congrArg (· + f 1) (inv t V)⟩,eq.symm ▸ price,paid.agree (-(f 1)) ?_,?_⟩
  · intro U _
    simp [v']
  intro U e
  simp [v',exactly U e]

#print axioms extend_centered
#print axioms extend_raw
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
