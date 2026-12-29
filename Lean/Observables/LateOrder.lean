import LatePaths
import LateCluster

/-!
# Commuting the limits under observable vacuum uniqueness at any thermal rank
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

theorem Fades.order (h : Fades l) (s : ThermalBound.Scalar l r) : Iterates l := by
  intro ι J B w m P p
  obtain ⟨N,g⟩ := w.grows
  exact g.time_first s p (h.reflects p)

theorem order_from_vacuum (s : ThermalBound.Scalar l r) (t : InfiniteBox.Theory l F ψ)
    (u : InfiniteBox.UniqueVacuum F ψ) :
    Iterates l ∧ ∃ μ, 0 < μ ∧ InfiniteBox.ClusterBound l μ := by
  have h := (fades_iff t s).mpr u
  refine ⟨h.order s,?_⟩
  obtain ⟨_,_,_,_,f,p,_,v,a⟩ := s
  exact ⟨_,v,t.cluster_of_gap (t.trace_gap f a p v) u⟩

theorem joint_from_vacuum (s : ThermalBound.Scalar l r) (t : InfiniteBox.Theory l F ψ)
    (u : InfiniteBox.UniqueVacuum F ψ) (g : Grows J B₀ N₀) (p : Function.Injective P.pos)
    (b : ∀ᶠ i in J, anchorTime N₀ i ≤ times i) :
    Tendsto (fun i => torus l (B₀ i).x (B₀ i).y P (times i)) J (𝓝 (plane l P)) :=
  g.together s p (((fades_iff t s).mpr u).reflects p) b

theorem obstruction (s : ThermalBound.Scalar l r) (g : Grows J B₀ N₀) (w : Upper P)
    (h : ∃ᶠ i in J, ∃ T, anchorTime N₀ i ≤ T ∧
      ε < dist (torus l (B₀ i).x (B₀ i).y P T) (plane l P)) (v : Period)
    (b : Upper (shift P v)) : ε ≤ √(|fluctuation l (shift P v)| * ((r:ℝ)-1)) := by
  by_contra! j
  obtain ⟨i,⟨T,p,k⟩,y⟩ := (h.and_eventually (g.restore w.1 v (g.displacement s b j))).exists
  exact k.not_ge (y T p)

#print axioms Fades.order
#print axioms order_from_vacuum
#print axioms joint_from_vacuum
#print axioms obstruction

end YMCS.Marked.InfiniteBox.Cylinder
