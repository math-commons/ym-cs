import TwoReadLate

/-!
# Uniform convergence in arbitrary time periods and the time-first limit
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

def CylinderLimit (J : Filter ι) (B : ι → Base) (l : ℕ) (P : Plan m) :=
  Tendsto (fun i => limit l (B i).x (B i).y P) J (𝓝 (plane l P))

def JointLimit (J : Filter ι) (B : ι → Base) (t : ι → ℝ) (l : ℕ) (P : Plan m) :=
  Tendsto (fun i => torus l (B i).x (B i).y P (t i)) J (𝓝 (plane l P))

theorem AtAll.time_first (a : AtAll J B₀ N₀ l P) (g : Grows J B₀ N₀)
    (p : Function.Injective P.pos) : CylinderLimit J B₀ l P := by
  refine Metric.tendsto_nhds.mpr fun ε v => ?_
  filter_upwards [a _ (half_pos v),g.clear p] with i b c
  exact (b.cylinder c).2.trans_lt (half_lt_self v)

theorem AtAll.joint (a : AtAll J B₀ N₀ l P) (u : ∀ᶠ i in J, anchorTime N₀ i ≤ times i) :
    JointLimit J B₀ times l P := by
  refine Metric.tendsto_nhds.mpr fun ε v => ?_
  filter_upwards [a _ (half_pos v),u] with i b c
  exact (b _ c).trans_lt (half_lt_self v)

lemma JointLimit.tests (a : JointLimit J B₀ times l P)
    (u : ∀ᶠ i in J, Probe (baseTrace Z₀ (B₀ i)) (anchorTime N₀ i) (times i)) :
    Tests J B₀ N₀ l P Z₀ := by
  intro ε e
  filter_upwards [u,Metric.tendsto_nhds.mp a _ e] with i h t
  exact ⟨times i,h,t.le⟩

theorem CylinderLimit.tests (a : CylinderLimit J B₀ l P) (g : Grows J B₀ N₀)
    (p : Function.Injective P.pos) (f : Replicas.Profile l Z₀) : Tests J B₀ N₀ l P Z₀ := by
  intro ε e
  filter_upwards [g.clear p,g.shorter,Metric.tendsto_nhds.mp a _ (half_pos e)] with i b c t
  have q := c.1.trans c.2
  obtain ⟨W,h⟩ := (regular f).trace.lists (B₀ i).px (B₀ i).py
  have z := (separated_iff (B₀ i).px (B₀ i).py).mpr ((eventually_ge_atTop _).mono b)
  have v := tends l (B₀ i).px (B₀ i).py z
  obtain ⟨T,u,w⟩ := ((eventual_probe h q).and (Metric.tendsto_nhds.mp v _ (half_pos e))).exists
  exact ⟨T,u,(dist_triangle _ _ _).trans ((add_le_add w.le t.le).trans_eq (add_halves ε))⟩

#print axioms AtAll.time_first
#print axioms AtAll.joint
#print axioms JointLimit.tests
#print axioms CylinderLimit.tests

end YMCS.Marked.InfiniteBox.Cylinder
