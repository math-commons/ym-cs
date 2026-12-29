import LatticePass

/-!
# Agreement of the joint limit with taking lattice volume first
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Discrete
open Padding
open Five.Exterior.Slab.AlongTime.Lattice (Ready Charge width height height_step width_height fits allowance allowance_pos budget budget_decay)
open Torus Torus.ShortTrace Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ hiding budget
open XJ.Match.Cross.Gram.Board
open XJ.Match hiding width
open LengthChange (Port rect count side mass)
open XJ.Match.Cross.Gram
open Shell.Unpaired hiding width
open Chart (dim)
open Stress (leafLog bareList bare_valid unitWeight)
variable {β ε α K H L R C η μ S : ℝ} {l : ℕ}
variable {n j m t s a b c u d r i : ℕ}
variable {T : Finset Vertex} {w : Mesh 1} {p : Fin m → Label}
variable {A : Fin m → Site (rect a b r r)} {D : Fin m → Site (rect a b r s)}
variable {ι : Type*} {φ : Filter ι} {G : ι → Mesh 1} {N M J : ι → ℕ}
variable {P : Pattern m} {Q E : Finset Vertex → Prop}
variable {L₀ : Period} {ξ : Locations m} {X : ι → Fin m → Axis → ℕ} {B₀ : ι → Mesh 1}
variable {F : Fin n → Vertex × Fin m} {U : Plan m}
open Five.Exterior.Slab.AlongTime.Lattice (SmallStart bootstrap)
open ThermalBound (Scalar)
variable {Z₀ : Period → ℝ}

variable {A₁ B₁ D₁ : ι → ℕ}

def Expands (G : ι → Mesh 1) (φ : Filter ι) (A B D : ι → ℕ) :=
  ∃ (m : ι → ℕ) (K : ℝ), 1 ≤ K ∧ Tendsto (fun i => (G i).a*m i) φ atTop ∧
    ∀ᶠ i in φ, Outer K (m i) (A i) (B i) (D i)

theorem volume_first (s : Scalar l 1) (h : Valid ⟨p,ξ⟩)
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) (x : TracksNat G φ X ξ) :
    Tendsto (fun i => thermodynamic (G i) l ⟨p,X i⟩) φ (𝓝 (plane l ⟨p,ξ⟩)) := by
  obtain ⟨Z₀,f,t⟩ := bootstrap s
  obtain ⟨L,a,b⟩ := ((inside_late h).and t).exists
  obtain ⟨H,k,o⟩ := prepare a f b v x
  apply via_cubes s a v x
  intro ε q
  filter_upwards [late_bill k q (le_refl (1:ℝ))] with j u
  exact o.mono fun _ r => (r.close u.1).trans_lt u.2

lemma Expands.outer (e : Expands G φ A₁ B₁ D₁)
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) (p : 0 < L) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ j, ∀ᶠ i in φ,
      Outer K (scale (initial G L i) j) (A₁ i) (B₁ i) (D₁ i) := by
  obtain ⟨m,K,k,y,w⟩ := e
  refine ⟨K,k,fun j => ?_⟩
  have t : Tendsto (fun i => (G i).a*scale (initial G L i) j) φ (𝓝 (2^j*L)) :=
    scale_tracks v p j
  filter_upwards [t.eventually (gt_mem_nhds (lt_add_one _)),
    y.eventually (eventually_ge_atTop (2^j*L+1)),w] with i a b c
  have z : scale (initial G L i) j ≤ m i := by
    exact_mod_cast (mul_le_mul_iff_right₀ (G i).pos).mp ((le_of_lt a).trans b)
  obtain ⟨n,g,u⟩ := c
  exact ⟨n,z.trans g,u⟩

theorem joint_nat (s : Scalar l 1) (h : Valid ⟨p,ξ⟩)
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) (x : TracksNat G φ X ξ)
    (e : Expands G φ A₁ B₁ D₁) :
    Tendsto (fun i => valueAt (G i) l ⟨p,X i⟩ (A₁ i) (B₁ i) (D₁ i)) φ
      (𝓝 (plane l ⟨p,ξ⟩)) := by
  obtain ⟨Z₀,f,t⟩ := bootstrap s
  obtain ⟨L,a,b⟩ := ((inside_late h).and t).exists
  obtain ⟨H,k,o⟩ := prepare a f b v x
  obtain ⟨K,r,j⟩ := e.outer v b.1
  apply via_cubes s a v x
  intro ε q
  filter_upwards [late_bill k q r] with n u
  filter_upwards [o,j n] with i d m
  exact (d.outer u.1 m).trans_lt u.2

#print axioms volume_first
#print axioms Expands.outer
#print axioms joint_nat

end YMCS.Marked.InfiniteBox.Discrete
