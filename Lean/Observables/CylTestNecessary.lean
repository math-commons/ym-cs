import CylTestLimits

/-!
# Necessity of a successful finite-period comparison at the true multiplicity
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
variable {S : Base} {R θ τ α : ℝ}
open Stress (effective heatMass)

theorem eventually_scores (h : HeatList (fun t => Stress.rect Z₀ t S.x S.y) W)
    (m : Stress.Edge W d) (v : Survives S l) :
    ∃ (x : Word S) (θ : ℝ), ∀ᶠ n : ℕ in atTop,
      Prepared x n θ ∧ 0 < points Z₀ l d θ x n := by
  obtain ⟨x,y⟩ := (tests S l).mp v
  have i := in_front x x
  have j := in_front (advance x 1) x
  obtain ⟨θ,p,q,b⟩ := positive_score m.1 y (noiseLimit S l (positioned x x))
    (noiseLimit S l (positioned (advance x 1) x))
  have t := score_tends d θ (rankAt_tends (S:=S) h m)
    (reading_tends (S:=S) l i) (reading_tends (S:=S) l j) (noise_tends (S:=S) l i)
    (noise_tends (S:=S) l j)
  refine ⟨x,θ,?_⟩
  filter_upwards [i.room (S:=S),j.room (S:=S),t.eventually (lt_mem_nhds b)] with n a c g
  exact ⟨⟨p,q,a,c⟩,g⟩

theorem passes_iff (f : Replicas.Profile l Z₀)
    (h : HeatList (fun t => Stress.rect Z₀ t S.x S.y) W) (a : Flat W d) (p : 0 < d) :
    (∃ (x : Word S) (n : ℕ) (θ : ℝ), Prepared x n θ ∧ 0 < points Z₀ l d θ x n) ↔
      Stress.Edge W d ∧ Survives S l := by
  constructor
  · rintro ⟨x,n,θ,r,b⟩
    obtain ⟨m,t,_⟩ := success f h a p r b
    exact ⟨m,t⟩
  rintro ⟨m,v⟩
  obtain ⟨x,θ,t⟩ := eventually_scores h m v
  obtain ⟨n,q⟩ := t.exists
  exact ⟨x,n,θ,q⟩

#print axioms eventually_scores
#print axioms passes_iff

end YMCS.Marked.InfiniteBox.Cylinder
