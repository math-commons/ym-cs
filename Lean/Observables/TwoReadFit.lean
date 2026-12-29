import TwoReadWeight

/-!
# Uniformly bounded marked expansions along any spatial exhaustion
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

lemma Grows.fixed_cut (g : Grows J B₀ N₀) (sp : Spectrum (Stress.rect Z₀))
    (f : Replicas.Profile l Z₀) (w : Upper P) :
    ∀ᶠ i in J, ∃ p : 0 < anchorTime N₀ i,
      Expansion (sp.heat _ _ (B₀ i).px (B₀ i).py) p
        (torus l (B₀ i).x (B₀ i).y P)
        (rp l (B₀ i).x (B₀ i).y P (anchorTime N₀ i) *
        heatMass (baseTrace Z₀ (B₀ i)) (sp.L (B₀ i).x (B₀ i).y) (anchorTime N₀ i)) := by
  filter_upwards [g.clear (pair_inj w w),g.clear w.1,g.1.eventually (upper_fits w),
    g.1.eventually (eventually_gt_atTop 0)] with i a b c d
  have t := fun h j => fit_expansion f (sp.heat _ _ (B₀ i).px (B₀ i).py)
    (B₀ i).px (B₀ i).py (by omega) c h j
  unfold anchorTime
  rw [← Cylinder.anchor]
  refine ⟨BoxControl.positive (by omega),t ?_ ?_⟩
  · rw [Cylinder.anchor]; exact a _ le_rfl
  rw [Cylinder.anchor]
  exact fun _ v => b _ v.le

lemma Grows.rp_limit (g : Grows J B₀ N₀) (s : ThermalBound.Scalar l d) (w : Upper P) :
    Tendsto (fun i => rp l (B₀ i).x (B₀ i).y P (anchorTime N₀ i)) J
      (𝓝 (sign P * plane l (pair P P)).re) :=
  (Complex.continuous_re.tendsto _).comp ((g.anchor s (pair_inj w w)).const_mul (sign P))

lemma Grows.bounded_cut (g : Grows J B₀ N₀) (sp : Spectrum (Stress.rect Z₀))
    (f : Replicas.Profile l Z₀) (a : Fast (Stress.rect Z₀) z 2 (pref 2) μ)
    (v : 0 < μ) (w : Upper P) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ i in J, ∃ (p : 0 < anchorTime N₀ i) (K : ℝ), |K| ≤ H ∧
      Expansion (sp.heat _ _ (B₀ i).px (B₀ i).py) p (torus l (B₀ i).x (B₀ i).y P) K := by
  have s : ThermalBound.Scalar l 2 := ⟨_,_,_,_,f,by decide,le_rfl,v,a⟩
  let A := |(sign P * plane l (pair P P)).re|+1
  have u : |(sign P * plane l (pair P P)).re| < A := lt_add_one _
  refine ⟨A*3,by unfold A;positivity,?_⟩
  filter_upwards [g.fixed_cut sp f w,(g.rp_limit s w).abs.eventually (gt_mem_nhds u),
    g.two_weights sp a v (LimitRank.pref_pos _) one_pos] with i t e r
  obtain ⟨p,k⟩ := t
  refine ⟨p,_,?_,k⟩
  erw [abs_mul,abs_of_pos (Stress.mass_pos (sp.heat _ _ (B₀ i).px (B₀ i).py) p)]
  exact mul_le_mul e.le r.2.2.1 (Stress.mass_pos (sp.heat _ _ (B₀ i).px (B₀ i).py) p).le
    (by unfold A;positivity)

#print axioms Grows.fixed_cut
#print axioms Grows.rp_limit
#print axioms Grows.bounded_cut

end YMCS.Marked.InfiniteBox.Cylinder
