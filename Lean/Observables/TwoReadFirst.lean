import TwoReadOrder

/-!
# A dyadic effective-count test of equality of the two orders of limits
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

def selected (Z₀ : Period → ℝ) (B : ι → Base) (N : ι → ℕ) (i : ι) :=
  firstTime (baseTrace Z₀ (B i)) (anchorTime N i)

def Difference (B : ι → Base) (N : ι → ℕ) (l : ℕ) (P : Plan m)
    (t : ι → ℝ) (i : ι) :=
  torus l (B i).x (B i).y P (t i) - torus l (B i).x (B i).y P (anchorTime N i)

lemma Grows.difference_iff (g : Grows J B₀ N₀) (s : ThermalBound.Scalar l d)
    (p : Function.Injective P.pos) (t : ι → ℝ) :
    Tendsto (Difference B₀ N₀ l P t) J (𝓝 0) ↔ JointLimit J B₀ t l P := by
  have y := g.anchor s p
  constructor
  · intro h
    have w := h.add y
    rw [zero_add] at w
    exact w.congr fun _ => sub_add_cancel _ _
  intro h
  have b := Filter.Tendsto.sub h y
  rw [sub_self] at b
  exact b

/-- The extra period depends only on the unmarked log trace. -/
theorem Grows.first_iff (g : Grows J B₀ N₀) (f : Replicas.Profile l Z₀)
    (a : Fast (Stress.rect Z₀) z 2 (pref 2) μ) (v : 0 < μ) (p : Function.Injective P.pos) :
    Tendsto (Difference B₀ N₀ l P (selected Z₀ B₀ N₀)) J (𝓝 0) ↔
      CylinderLimit J B₀ l P := by
  have s : ThermalBound.Scalar l 2 := ⟨_,_,_,_,f,by decide,le_rfl,v,a⟩
  rw [g.difference_iff s p,g.order_two s p]
  apply g.probe_time f a v p
  filter_upwards [g.shorter] with i e
  obtain ⟨W,h⟩ := (regular f).trace.lists (B₀ i).px (B₀ i).py
  exact first_probe h (e.1.trans e.2)

theorem Grows.all_iff (g : Grows J B₀ N₀) (s : ThermalBound.Scalar l 2)
    (p : Function.Injective P.pos) :
    CylinderLimit J B₀ l P ↔
    ∀ t : ι → ℝ, (∀ᶠ i in J, anchorTime N₀ i ≤ t i) → JointLimit J B₀ t l P := by
  refine ⟨fun w _ u => ((g.order_two s p).mp w).joint u,?_⟩
  intro h
  have ss := s
  obtain ⟨Z₀,z,d,μ,f,r,b,v,a⟩ := ss
  rcases (show d=1 ∨ d=2 by omega) with q|q
  · exact (g.rank_one_all ⟨_,_,_,_,f,r,by omega,v,a⟩ p).time_first g p
  subst d
  apply (g.first_iff f a v p).mp
  apply (g.difference_iff s p _).mpr
  apply h
  filter_upwards [g.shorter] with i e
  obtain ⟨W,k⟩ := (regular f).trace.lists (B₀ i).px (B₀ i).py
  exact (first_probe k (e.1.trans e.2)).1

#print axioms Grows.difference_iff
#print axioms Grows.first_iff
#print axioms Grows.all_iff

end YMCS.Marked.InfiniteBox.Cylinder
