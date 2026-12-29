import TwoReadModel

/-!
# A shorter cut for every exhaustion of comparable spatial bases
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

def halve (N : ι → ℕ) (i : ι) := N i / 2

lemma Grows.smaller (g : Grows J B₀ N₀) :
    Grows J B₀ (Cylinder.halve N₀) := by
  obtain ⟨q,M,w⟩ := g
  constructor
  · refine tendsto_atTop.mpr fun k => ?_
    exact (q.eventually (eventually_ge_atTop (2*k))).mono fun i u => by
      unfold Cylinder.halve;omega
  refine ⟨3*max M 1,?_⟩
  filter_upwards [q.eventually (eventually_ge_atTop 2),w] with i b t
  have u : 2*(Cylinder.halve N₀ i:ℝ) ≤ 2*(N₀ i:ℝ) := by
    gcongr
    exact Nat.div_le_self _ _
  have v : (N₀ i:ℝ) ≤ 3*(Cylinder.halve N₀ i:ℝ) := by
    exact_mod_cast (show N₀ i ≤ 3*(N₀ i/2) by omega)
  have e : M*(2*N₀ i) ≤ 3*max M 1*(2*Cylinder.halve N₀ i) := by
    apply (mul_le_mul_of_nonneg_right (le_max_left M 1) (by positivity : 0 ≤ 2*(N₀ i:ℝ))).trans
    linarith only [mul_le_mul_of_nonneg_left v (le_trans zero_le_one (le_max_right M 1))]
  exact ⟨⟨u.trans t.1.1,t.1.2.trans e⟩,⟨u.trans t.2.1,t.2.2.trans e⟩⟩

lemma Grows.shorter (g : Grows J B₀ N₀) :
    ∀ᶠ i in J, 0 < anchorTime (halve N₀) i ∧ anchorTime (halve N₀) i < anchorTime N₀ i := by
  filter_upwards [g.smaller.1.eventually (eventually_gt_atTop 0)] with i u
  unfold anchorTime
  constructor
  · positivity
  have a : halve N₀ i < N₀ i := by unfold halve at *;omega
  gcongr

def baseTrace (Z₀ : Period → ℝ) (S : Base) (t : ℝ) := Stress.rect Z₀ t S.x S.y

lemma Grows.bands_at (g : Grows J B₀ N₀) (sp : Spectrum (Stress.rect Z₀))
    (a : Fast (Stress.rect Z₀) z d C μ) (p : 0 < d) (v : 0 < μ) (b : 0 < C) :
    ∀ᶠ i in J, BandAt (sp.L (B₀ i).x (B₀ i).y) (baseTrace Z₀ (B₀ i)) d
      (anchorTime N₀ i) (z*((B₀ i).x*(B₀ i).y)) C μ := by
  obtain ⟨y,M,h⟩ := g
  filter_upwards [h,(grow_two.comp y).eventually (bands a p v b sp M)] with i x w
  exact w _ x.1 _ x.2

#print axioms Grows.smaller
#print axioms Grows.shorter
#print axioms Grows.bands_at

end YMCS.Marked.InfiniteBox.Cylinder
