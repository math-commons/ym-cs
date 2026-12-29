import LongIterate

/-!
# The iterated limit agrees with the comparable-box state on all growing bases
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
open LimitRank (Fast pref Uniform)
variable {sp : Spectrum (Stress.rect Z₀)} {κ η δ ε γ M ρ σ : ℝ} {i : ℕ}
variable {ι : Type*} {J : Filter ι} {B₀ : ι → Base} {times : ι → ℝ} {N₀ : ι → ℕ}

def Grows (J : Filter ι) (B₀ : ι → Base) (N₀ : ι → ℕ) :=
  Tendsto N₀ J atTop ∧ ∃ M : ℝ, ∀ᶠ i in J, crossSection (N₀ i) M (B₀ i).x (B₀ i).y

lemma error_zero (p : 0 < κ) (w : Tendsto N₀ J atTop) (C : ℝ) :
    Tendsto (fun i => C*exp (-κ)^(N₀ i)) J (𝓝 0) := by
  have z := ((tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos p))).comp w).const_mul C
  rwa [mul_zero] at z

theorem Unrestricted.iterated (h : Unrestricted l κ) (q : 0 < κ)
    (a : Grows J B₀ N₀) (p : Function.Injective P.pos) :
    (∀ᶠ i in J, Tendsto (torus l (B₀ i).x (B₀ i).y P) atTop
      (𝓝 (limit l (B₀ i).x (B₀ i).y P))) ∧
    Tendsto (fun i => limit l (B₀ i).x (B₀ i).y P) J (𝓝 (plane l P)) := by
  obtain ⟨K,_,f⟩ := h P p
  obtain ⟨b,M,v⟩ := a
  constructor
  · filter_upwards [v,b.eventually (f M)] with i r u
    exact tends l (B₀ i).px (B₀ i).py (u _ _ r).1
  refine Metric.tendsto_nhds.mpr fun ε y => ?_
  filter_upwards [v,b.eventually (f M),(error_zero q b K).eventually (gt_mem_nhds y)] with i r u z
  exact (u _ _ r).2.1.trans_lt z

theorem Unrestricted.joint (h : Unrestricted l κ) (q : 0 < κ)
    (a : Grows J B₀ N₀) (p : Function.Injective P.pos) (t : ∀ᶠ i in J, 2*(N₀ i:ℝ) ≤ times i) :
    Tendsto (fun i => torus l (B₀ i).x (B₀ i).y P (times i)) J (𝓝 (plane l P)) := by
  obtain ⟨K,_,f⟩ := h P p
  obtain ⟨b,M,v⟩ := a
  refine Metric.tendsto_nhds.mpr fun ε y => ?_
  filter_upwards [v,b.eventually (f M),t,(error_zero q b K).eventually (gt_mem_nhds y)]
    with i r u w z
  exact ((u _ _ r).2.2 _ w).2.trans_lt z

theorem Extended.joint (h : Extended l sp d γ κ) (q : 0 < κ)
    (a : Grows J B₀ N₀) (p : Function.Injective P.pos)
    (t : ∀ᶠ i in J, 2*(N₀ i:ℝ) ≤ times i ∧ times i ≤ 2*N₀ i * exp (γ*(2*N₀ i))) :
    Tendsto (fun i => torus l (B₀ i).x (B₀ i).y P (times i)) J (𝓝 (plane l P)) := by
  obtain ⟨K,_,f⟩ := h P p
  obtain ⟨b,M,v⟩ := a
  refine Metric.tendsto_nhds.mpr fun ε y => ?_
  filter_upwards [v,b.eventually (f M),t,(error_zero q b K).eventually (gt_mem_nhds y)]
    with i r u w z
  exact (u _ _ r _ w.1 (Or.inr w.2)).2.trans_lt z

#print axioms error_zero
#print axioms Unrestricted.iterated
#print axioms Unrestricted.joint
#print axioms Extended.joint

end YMCS.Marked.InfiniteBox.Cylinder
