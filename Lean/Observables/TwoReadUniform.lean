import TwoReadTest

/-!
# The probe and all late times are equivalent at thermal rank two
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

theorem Grows.probe_upper (g : Grows J B₀ N₀) (f : Replicas.Profile l Z₀)
    (a : Fast (Stress.rect Z₀) z 2 (pref 2) μ) (v : 0 < μ)
    (w : Upper P) (h : Tests J B₀ N₀ l P Z₀) : AtAll J B₀ N₀ l P := by
  obtain ⟨sp⟩ := spectra (regular f).trace
  have s : ThermalBound.Scalar l 2 := ⟨_,_,_,_,f,by decide,le_rfl,v,a⟩
  obtain ⟨H,_,y⟩ := g.smaller.bounded_cut sp f a v w
  intro ε e
  obtain ⟨δ,q,k⟩ := cost_small H (plane l P) e
  filter_upwards [g.shorter,y,g.two_weights sp a v (LimitRank.pref_pos _) q,
    Metric.tendsto_nhds.mp (g.anchor s w.1) δ q,h δ q] with i r b z t u
  obtain ⟨p,K,j,c⟩ := b
  exact u.uniform c r.2 z j t.le k

lemma Grows.translate_tests (g : Grows J B₀ N₀) (p : Function.Injective P.pos)
    (w : Tests J B₀ N₀ l P Z₀) (D : Period) :
    Tests J B₀ N₀ l (shift P D) Z₀ := by
  intro δ e
  filter_upwards [g.clear p,w δ e] with i q t
  obtain ⟨V,h,b⟩ := t
  refine ⟨V,h,?_⟩
  unfold torus at b
  rw [translation l (q V h.1) D,plane_translate l p D] at b
  exact b

theorem Grows.probe_iff (g : Grows J B₀ N₀) (f : Replicas.Profile l Z₀)
    (a : Fast (Stress.rect Z₀) z 2 (pref 2) μ) (v : 0 < μ) (p : Function.Injective P.pos) :
    Tests J B₀ N₀ l P Z₀ ↔ AtAll J B₀ N₀ l P := by
  refine ⟨fun h ε e => ?_,fun w => w.tests Z₀⟩
  have u : Upper (shift P (offset P)) := ⟨(moved p).1,fun i => (moved p).2 i 2⟩
  exact g.restore p _ (g.probe_upper f a v u (g.translate_tests p h _) ε e)

#print axioms Grows.probe_upper
#print axioms Grows.translate_tests
#print axioms Grows.probe_iff

end YMCS.Marked.InfiniteBox.Cylinder
