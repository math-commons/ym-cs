import ReadTimeCut

/-!
# Choose periods using only the unmarked spectrum before choosing any word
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

def TimeSets (J : Filter ι) (B : ι → Base) (N : ι → ℕ)
    (sp : Spectrum (Stress.rect Z₀)) (d : ℕ) (A : ι → Finset ℝ) :=
  ∀ᶠ i in J, SampleTimes (sp.L (B i).x (B i).y) d (anchorTime N i) (A i)

theorem Grows.time_sets (g : Grows J B₀ N₀) (sp : Spectrum (Stress.rect Z₀)) (p : 0 < d) :
    ∃ A, TimeSets J B₀ N₀ sp d A := by
  have z (i : ι) : ∃ A, 0 < anchorTime N₀ i →
      SampleTimes (sp.L (B₀ i).x (B₀ i).y) d (anchorTime N₀ i) A := by
    by_cases b : 0 < anchorTime N₀ i
    · obtain ⟨A,t⟩ := sample_times (sp.heat _ _ (B₀ i).px (B₀ i).py) b p
      exact ⟨A,fun _ => t⟩
    exact ⟨∅,fun e => (b e).elim⟩
  choose A v using z
  exact ⟨A,g.shorter.mono fun i t => v i (t.1.trans t.2)⟩

def FewTimes (J : Filter ι) (N : ι → ℕ) (d : ℕ) (A : ι → Finset ℝ) :=
  ∀ᶠ i in J, anchorTime N i ∈ A i ∧
    ((A i).erase (anchorTime N i)).card ≤ d-1 ∧ ∀ t ∈ A i, anchorTime N i ≤ t

theorem TimeSets.few (u : TimeSets J B₀ N₀ sp d A₀) : FewTimes J N₀ d A₀ :=
  u.mono fun _ w => w.size

def AtTimes (J : Filter ι) (B : ι → Base) (A : ι → Finset ℝ) (l : ℕ) (P : Plan m) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ i in J,
    ∀ t ∈ A i, dist (torus l (B i).x (B i).y P t) (plane l P) ≤ δ

lemma AtAll.at_times (a : AtAll J B₀ N₀ l P) (y : FewTimes J N₀ d A₀) :
    AtTimes J B₀ A₀ l P := by
  intro δ e
  filter_upwards [a δ e,y] with i b v
  exact fun t h => b t (v.2.2 _ h)

#print axioms Grows.time_sets
#print axioms TimeSets.few
#print axioms AtAll.at_times

end YMCS.Marked.InfiniteBox.Cylinder
