import ReadTimeTail

/-!
# Uniform control of the representing vector at a prescribed thermal rank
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

lemma Grows.rank_cut (g : Grows J B₀ N₀) (sp : Spectrum (Stress.rect Z₀))
    (f : Replicas.Profile l Z₀) (a : Fast (Stress.rect Z₀) z d (pref d) μ)
    (r : 0 < d) (v : 0 < μ) (w : Upper P) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ i in J, ∃ (p : 0 < anchorTime N₀ i) (K : ℝ), |K| ≤ H ∧
      Expansion (sp.heat _ _ (B₀ i).px (B₀ i).py) p (torus l (B₀ i).x (B₀ i).y P) K := by
  have s : ThermalBound.Scalar l d := ⟨_,_,_,_,f,r,le_rfl,v,a⟩
  let A := |(sign P * plane l (pair P P)).re|+1
  have u : |(sign P * plane l (pair P P)).re| < A := lt_add_one _
  refine ⟨A*((d:ℝ)+1),by unfold A;positivity,?_⟩
  filter_upwards [g.fixed_cut sp f w,(g.rp_limit s w).abs.eventually (gt_mem_nhds u),
    g.population sp a r v (LimitRank.pref_pos _) one_pos] with i t e r
  obtain ⟨p,k⟩ := t
  refine ⟨p,_,?_,k⟩
  erw [abs_mul,abs_of_pos (Stress.mass_pos (sp.heat _ _ (B₀ i).px (B₀ i).py) p)]
  exact mul_le_mul e.le r.1 (Stress.mass_pos (sp.heat _ _ (B₀ i).px (B₀ i).py) p).le
    (by unfold A;positivity)

#print axioms Grows.rank_cut

end YMCS.Marked.InfiniteBox.Cylinder
