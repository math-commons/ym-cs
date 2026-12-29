import ReadTimeDifferences

/-!
# A thermal rank ceiling gives a common finite test for all the clover products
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

theorem all_periods :
    AtAll J B₀ N₀ l P ↔
      ∀ t : ι → ℝ, (∀ᶠ i in J, anchorTime N₀ i ≤ t i) → JointLimit J B₀ t l P := by
  refine ⟨fun a _ u => a.joint u,?_⟩
  intro h ε e
  have y (i) : ∃ T, anchorTime N₀ i ≤ T ∧
      (dist (torus l (B₀ i).x (B₀ i).y P T) (plane l P) ≤ ε →
        InsideRadius (B₀ i) l P (anchorTime N₀ i) ε) := by
    by_cases u : InsideRadius (B₀ i) l P (anchorTime N₀ i) ε
    · exact ⟨_,le_rfl,fun _ => u⟩
    unfold InsideRadius at u
    push Not at u
    obtain ⟨T,p,q⟩ := u
    exact ⟨T,p,fun w => (q.not_ge w).elim⟩
  choose t u q using y
  filter_upwards [Metric.tendsto_nhds.mp (h t (.of_forall u)) ε e] with i a
  exact q i a.le

theorem Grows.finite_test (g : Grows J B₀ N₀) (s : ThermalBound.Scalar l r) :
    ∃ A : ι → Finset ℝ, FewTimes J N₀ r A ∧
      ∀ {m : ℕ} (P : Plan m), Function.Injective P.pos →
        (ExtraReadings J B₀ N₀ A l P ↔ AtAll J B₀ N₀ l P) := by
  obtain ⟨Z₀,z,d,μ,f,p,b,v,a⟩ := s
  obtain ⟨sp⟩ := spectra (regular f).trace
  obtain ⟨A,t⟩ := g.time_sets sp p
  refine ⟨A,?_,fun _ w => t.readings g f a p v w⟩
  filter_upwards [t.few] with i h
  exact ⟨h.1,h.2.1.trans (Nat.sub_le_sub_right b 1),h.2.2⟩

theorem Grows.finite_paths (g : Grows J B₀ N₀) (s : ThermalBound.Scalar l r) :
    ∃ A : ι → Finset ℝ, FewTimes J N₀ r A ∧
      ∀ {m : ℕ} (P : Plan m), Function.Injective P.pos →
        (ExtraReadings J B₀ N₀ A l P ↔
          ∀ t : ι → ℝ, (∀ᶠ i in J, anchorTime N₀ i ≤ t i) → JointLimit J B₀ t l P) := by
  obtain ⟨A,h,w⟩ := g.finite_test s
  exact ⟨A,h,fun P p => (w P p).trans all_periods⟩

#print axioms all_periods
#print axioms Grows.finite_test
#print axioms Grows.finite_paths

end YMCS.Marked.InfiniteBox.Cylinder
