import TiltActual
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

structure Separation (b N R r : ℝ) (m i j : ℕ) : Prop where
  cap : R^2 ≤ Real.exp (b*N/2)
  price : i*(32*R^2*Real.exp (-(b*N/2))) ≤ Real.exp (-(8*r))
  disk : m*(3*(j:ℝ)) + 3*(i:ℝ) ≤ Real.exp r
  size : 4 ≤ r

theorem step (f₀ : Certified μ A b R f) (g₀ : Certified μ B b R g)
    (p : 0 < R) (hb : 0 ≤ b) (dim : Module.finrank ℝ E = 3)
    (zero : ∀ i, A.d i i = 0) (deg : Sheets.Degree A.proj m)
    (q : Copies A.proj R f) (s : Separation b N R r m (Fintype.card ι) (Fintype.card J))
    (h : ∀ x ∈ box J R, Near ξ (Real.exp (-(8*r))) ((g x)^m) (f (pull A.proj x))) :
    Near ξ (Real.exp (-r)) ((∫ x, g x ∂product μ R)^m) (∫ x, f x ∂product μ R) := by
  letI := prob_cube J μ p
  obtain ⟨a,G,t,e⟩ := f₀
  obtain ⟨y,P,u,v⟩ := g₀
  have j := t.diagonal p hb dim zero deg (copies_of_raw q a e) s.cap
  rw [sum_packet p μ v,sum_packet p μ e]
  apply integrated (cube μ p) convex_cube.isPreconnected deg.1 (pull_cont A.proj)
    u.law.choose_spec t.law.choose_spec (origin J p.le) u.zero t.zero y
    (fun w z => (j w z).trans s.price) _ s.size s.disk
  intro x hx
  have l := h x hx
  rwa [v x hx,e _ (pull_in hx _)] at l

end TiltDisk
end YMCS.SignedCover
end
