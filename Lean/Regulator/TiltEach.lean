import TiltSelected
import TiltAveraged
set_option autoImplicit false
open Set Filter Metric
open scoped Topology Classical
noncomputable section
namespace YMCS.SignedCover
namespace TiltDisk
open Complex

open MeasureTheory Gibbs Conditioned Function
variable {ι J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R b N : ℝ} {A : Conditioning.Cover ι J N} {G : (ι → E) → ℂ}
    {proj : ι → J} {m : ℕ}
variable [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
variable {f : (ι → E) → ℂ} {r : ℝ}
variable [Fintype J] [DecidableEq J]
    {K : Type} {L : ℝ} {B : Conditioning.Cover J K L} {g : (J → E) → ℂ} {ξ : ℂ}


structure PerSite (b N R r V : ℝ) (m i j : ℕ) : Prop where
  cap : R^2 ≤ Real.exp (b*N/2)
  price : i*(32*R^2*Real.exp (-(b*N/2))) ≤ V*Real.exp (-(8*r))
  disk : m*(3*(j:ℝ)) + 3*(i:ℝ) ≤ V*Real.exp r
  size : 4 ≤ r
  vol : 0 < V

theorem each_step {h k : ℂ} {V : ℝ}
    (f₀ : Selected μ A b R f k) (g₀ : Selected μ B b R g h)
    (p : 0 < R) (hb : 0 ≤ b) (dim : Module.finrank ℝ E = 3)
    (zero : ∀ i, A.d i i = 0) (deg : Sheets.Degree A.proj m)
    (q : Copies A.proj R f)
    (s : PerSite b N R r V m (Fintype.card ι) (Fintype.card J))
    {W : ↥(box (E := E) J R) → ℂ} (cw : Continuous W) (bw : ∀ x, ‖W x‖ ≤ V*Real.exp (-(8*r)))
    (raw : ∀ x : ↥(box J R), (g x)^m = f (pull A.proj x)*ξ*exp (W x)) :
    let y := W ⟨0,origin J p.le⟩ + ((m:ℂ)*h - k)
    ‖y‖ ≤ V*Real.exp (-r) ∧
      (∫ x, g x ∂product μ R)^m = (∫ x, f x ∂product μ R)*ξ*exp y := by
  letI := prob_cube J μ p
  obtain ⟨a,G,L,t,b',rfl,e⟩ := f₀
  obtain ⟨y,P,H,u,c',rfl,v⟩ := g₀
  have j := t.diagonal p hb dim zero deg (copies_of_raw q a e) s.cap
  rw [sum_packet p μ v,sum_packet p μ e]
  apply average_integral (cube μ p) convex_cube.isPreconnected deg.1 (pull_cont A.proj)
    c' b' (origin J p.le) u.zero t.zero y
    (fun w z => (j w z).trans s.price) cw bw _ s.size s.vol s.disk
  intro x
  have l := raw x
  rwa [v _ x.property,e _ (pull_in x.property _)] at l

end TiltDisk
end YMCS.SignedCover
end
