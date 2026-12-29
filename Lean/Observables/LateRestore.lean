import LateDisplacement

/-!
# Recovering the original word after a translation into the positive half
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
open LimitRank (Fast pref Uniform)
variable {sp : Spectrum (Stress.rect Z₀)} {κ η δ ε γ M ρ σ : ℝ} {i : ℕ}
variable {ι : Type*} {J : Filter ι} {B₀ : ι → Base} {times : ι → ℝ} {N₀ : ι → ℕ}
open scoped NNReal InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ψ : StateWord → E} {F : CommonTime.Flow E}
open CommonTime (Gap excited)

def ReflectsAway (l : ℕ) (P : Plan m) :=
  ∀ δ : ℝ, 0 < δ → ∃ v : Period, Upper (shift P v) ∧ |fluctuation l (shift P v)| < δ

lemma Grows.restore (g : Grows J B₀ N₀) (w : Function.Injective P.pos) (v : Period)
    (h : ∀ᶠ i in J, InsideRadius (B₀ i) l (shift P v) (anchorTime N₀ i) ε) :
    ∀ᶠ i in J, InsideRadius (B₀ i) l P (anchorTime N₀ i) ε := by
  filter_upwards [g.clear w,h] with i a b
  intro t e
  unfold torus
  rw [translation l (a t e) v,plane_translate l w v]
  exact b _ e

lemma Grows.near (g : Grows J B₀ N₀) (s : ThermalBound.Scalar l r)
    (w : Function.Injective P.pos) (h : ReflectsAway l P) (e : 0 < ε) :
    ∀ᶠ i in J, InsideRadius (B₀ i) l P (anchorTime N₀ i) ε := by
  have t : Tendsto (fun u : ℝ => √(u*((r:ℝ)-1))) (𝓝[>] 0) (𝓝 0) := by
    have w : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have b := (w.mul_const ((r:ℝ)-1)).sqrt
    rw [zero_mul,Real.sqrt_zero] at b
    exact b
  obtain ⟨δ,d,j⟩ := ((eventually_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)) (a:=(0:ℝ))).and
    (t.eventually (gt_mem_nhds e))).exists
  obtain ⟨v,b,k⟩ := h δ d
  apply g.restore w v
  apply g.displacement s b
  rcases r with _|r
  · obtain ⟨_,_,_,_,_,p,q,_⟩ := s
    omega
  exact lt_of_le_of_lt (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right k.le
    (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) r]))) j

#print axioms Grows.restore
#print axioms Grows.near

end YMCS.Marked.InfiniteBox.Cylinder
