import ReadTimeEquivalence

/-!
# Compare only the extra periods to the initial reading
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

def ExtraReadings (J : Filter ι) (B : ι → Base) (N : ι → ℕ)
    (A : ι → Finset ℝ) (l : ℕ) (P : Plan m) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ i in J, ∀ t ∈ (A i).erase (anchorTime N i),
    dist (torus l (B i).x (B i).y P t) (torus l (B i).x (B i).y P (anchorTime N i)) ≤ δ

theorem FewTimes.differences (t : FewTimes J N₀ d A₀) (g : Grows J B₀ N₀)
    (s : ThermalBound.Scalar l d) (w : Function.Injective P.pos) :
    ExtraReadings J B₀ N₀ A₀ l P ↔ AtTimes J B₀ A₀ l P := by
  constructor
  · intro v ε e
    filter_upwards [v _ (half_pos e),Metric.tendsto_nhds.mp (g.anchor s w) _ (half_pos e)]
      with i h q
    intro T m
    by_cases a : T = anchorTime N₀ i
    · exact a.symm ▸ (q.trans (half_lt_self e)).le
    exact (dist_triangle _ _ _).trans
      ((add_le_add (h _ (mem_erase.mpr ⟨a,m⟩)) q.le).trans_eq (add_halves _))
  intro v ε e
  filter_upwards [t,v _ (half_pos e)] with i y h
  intro T m
  exact (dist_triangle_right _ _ _).trans
    ((add_le_add (h T (mem_erase.mp m).2) (h _ y.1)).trans_eq (add_halves _))

theorem TimeSets.readings (t : TimeSets J B₀ N₀ sp d A₀) (g : Grows J B₀ N₀)
    (f : Replicas.Profile l Z₀) (a : Fast (Stress.rect Z₀) z d (pref d) μ)
    (p : 0 < d) (v : 0 < μ) (w : Function.Injective P.pos) :
    ExtraReadings J B₀ N₀ A₀ l P ↔ AtAll J B₀ N₀ l P :=
  (t.few.differences g ⟨_,_,_,_,f,p,le_rfl,v,a⟩ w).trans (t.iff_all g f a p v w)

#print axioms FewTimes.differences
#print axioms TimeSets.readings

end YMCS.Marked.InfiniteBox.Cylinder
