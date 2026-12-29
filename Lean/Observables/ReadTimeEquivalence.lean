import ReadTimeChoice

/-!
# The finite set controls all long periods for each separated product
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

variable {ι : Type*} {J : Filter ι} {B₀ : ι → Base} {times : ι → ℝ} {N₀ : ι → ℕ}
open scoped InnerProductSpace ENNReal
open Stress (unitWeight heatMass unit_bounds heat_mass_sum)
variable {R Q : ℝ} {g : ℝ → ℂ}
open LimitRank (Fast pref Uniform)
variable {κ η δ ε γ M ρ σ τ : ℝ} {c₀ c₁ c₂ : ℂ} {sp : Spectrum (Stress.rect Z₀)}
variable {S : Base}
variable {A₀ : ι → Finset ℝ}

theorem TimeSets.upper (t : TimeSets J B₀ N₀ sp d A₀) (g : Grows J B₀ N₀)
    (f : Replicas.Profile l Z₀) (a : Fast (Stress.rect Z₀) z d (pref d) μ)
    (p : 0 < d) (v : 0 < μ) (w : Upper P) (h : AtTimes J B₀ A₀ l P) :
    AtAll J B₀ N₀ l P := by
  obtain ⟨H,_,y⟩ := g.smaller.rank_cut sp f a p v w
  intro ε e
  obtain ⟨δ,q,k⟩ := uniform_cost H (plane l P) d e
  filter_upwards [t,g.shorter,y,g.population sp a p v (LimitRank.pref_pos _) q,h δ q]
    with i s r b z u
  obtain ⟨p,K,j,c⟩ := b
  have l := c.approximate r.2 z.2 j (plane l P)
  intro T x
  exact (s.bound l (sp.heat _ _ (B₀ i).px (B₀ i).py)
    (r.1.trans r.2) z.1 (by positivity) q.le u x).trans k.le

lemma AtTimes.translate (h : AtTimes J B₀ A₀ l P) (t : FewTimes J N₀ d A₀)
    (g : Grows J B₀ N₀) (w : Function.Injective P.pos) (D : Period) :
    AtTimes J B₀ A₀ l (shift P D) := by
  intro δ e
  filter_upwards [t,g.clear w,h δ e] with i s c u
  intro V y
  have b := u V y
  unfold torus at b
  rw [translation l (c V (s.2.2 V y)) D,plane_translate l w D] at b
  exact b

theorem TimeSets.iff_all (t : TimeSets J B₀ N₀ sp d A₀) (g : Grows J B₀ N₀)
    (f : Replicas.Profile l Z₀) (a : Fast (Stress.rect Z₀) z d (pref d) μ)
    (p : 0 < d) (v : 0 < μ) (w : Function.Injective P.pos) :
    AtTimes J B₀ A₀ l P ↔ AtAll J B₀ N₀ l P := by
  refine ⟨fun h ε e => ?_,fun u => u.at_times t.few⟩
  have u : Upper (shift P (offset P)) := ⟨(moved w).1,fun i => (moved w).2 i 2⟩
  exact g.restore w _ (t.upper g f a p v u (h.translate t.few g w _) ε e)

#print axioms TimeSets.upper
#print axioms AtTimes.translate
#print axioms TimeSets.iff_all

end YMCS.Marked.InfiniteBox.Cylinder
