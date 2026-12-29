import TwoReadPaths

/-!
# At rank at most two the time-first test controls unrestricted time growth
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

theorem Grows.rank_one_all (g : Grows J B₀ N₀) (s : ThermalBound.Scalar l 1)
    (p : Function.Injective P.pos) : AtAll J B₀ N₀ l P := by
  obtain ⟨_,κ,q,w⟩ := rank_one s
  obtain ⟨K,_,f⟩ := w _ p
  obtain ⟨b,M,v⟩ := g
  intro ε e
  filter_upwards [v,b.eventually (f M),(error_zero q b K).eventually (gt_mem_nhds e)] with i r u z
  exact fun T a => ((u _ _ r).2.2 T a).2.trans z.le

theorem Grows.order_two (g : Grows J B₀ N₀) (s : ThermalBound.Scalar l 2)
    (p : Function.Injective P.pos) :
    CylinderLimit J B₀ l P ↔ AtAll J B₀ N₀ l P := by
  refine ⟨fun w => ?_,fun a => a.time_first g p⟩
  obtain ⟨Z₀,z,d,μ,f,r,b,v,a⟩ := s
  rcases (show d=1 ∨ d=2 by omega) with q|q
  · exact g.rank_one_all ⟨_,_,_,_,f,r,by omega,v,a⟩ p
  subst d
  exact (g.probe_iff f a v p).mp (w.tests g p f)

theorem Grows.probe_time (g : Grows J B₀ N₀) (f : Replicas.Profile l Z₀)
    (a : Fast (Stress.rect Z₀) z 2 (pref 2) μ) (v : 0 < μ) (p : Function.Injective P.pos)
    (h : ∀ᶠ i in J, Probe (baseTrace Z₀ (B₀ i)) (anchorTime N₀ i) (times i)) :
    JointLimit J B₀ times l P ↔ AtAll J B₀ N₀ l P :=
  ⟨fun b => (g.probe_iff f a v p).mp (b.tests h),fun b => b.joint (h.mono fun _ t => t.1)⟩

theorem joint_of_iterated {ι : Type} {J : Filter ι} {B₀ : ι → Base}
    {N₀ : ι → ℕ} {times : ι → ℝ} (s : ThermalBound.Scalar l 2) (h : Iterates l)
    (g : Grows J B₀ N₀) (p : Function.Injective P.pos)
    (u : ∀ᶠ i in J, anchorTime N₀ i ≤ times i) : JointLimit J B₀ times l P := by
  have b : ComparableBases J B₀ := by
    obtain ⟨q,M,e⟩ := g
    refine ⟨anchorTime N₀,max M 1,lt_of_lt_of_le one_pos (le_max_right _ _),grow_two.comp q,?_⟩
    filter_upwards [e] with i a
    have t := mul_le_mul_of_nonneg_right (le_max_left M 1)
      (show 0 ≤ anchorTime N₀ i by unfold anchorTime;positivity)
    exact ⟨⟨a.1.1,a.1.2.trans t⟩,⟨a.2.1,a.2.2.trans t⟩⟩
  exact ((g.order_two s p).mp (h b P p).2).joint u

#print axioms Grows.rank_one_all
#print axioms Grows.order_two
#print axioms Grows.probe_time
#print axioms joint_of_iterated

end YMCS.Marked.InfiniteBox.Cylinder
