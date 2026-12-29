import LatticeEvery

/-!
# The joint continuum and thermodynamic limit on all growing rectangular tori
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
variable {O : ι → Observation 1 m} {f : Period} {D₀ : ι → Period}
variable {Y₀ : ι → Locations m} {o : Observation 1 m} {V : Set (Locations m)}

lemma fits_late (e : Escape φ (fun i => lengths (G i)))
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) (p : 0 < L) (j : ℕ) :
    ∀ᶠ i in φ, ∀ k, scale (initial G L i) j ≤ number (G i) k := by
  have t : Tendsto (fun i => (G i).a*scale (initial G L i) j) φ (𝓝 (2^j*L)) :=
    scale_tracks v p j
  refine eventually_all.mpr fun k => ?_
  filter_upwards [t.eventually (gt_mem_nhds (lt_add_one _)),
    (e k).eventually (eventually_ge_atTop (2^j*L+1))] with i a b
  exact_mod_cast (mul_le_mul_iff_right₀ (G i).pos).mp ((le_of_lt a).trans b)

theorem joint_nat_all (s : Scalar l 1) (h : Valid ⟨p,ξ⟩)
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) (x : TracksNat G φ X ξ)
    (e : Escape φ (fun i => lengths (G i))) :
    Tendsto (fun i => valueAt (G i) l ⟨p,X i⟩ (number (G i) 0) (number (G i) 1)
      (number (G i) 2)) φ (𝓝 (plane l ⟨p,ξ⟩)) := by
  obtain ⟨Z₀,f,t⟩ := bootstrap s
  obtain ⟨L,a,b⟩ := ((inside_late h).and t).exists
  obtain ⟨H,k,o⟩ := prepare a f b v x
  apply via_cubes s a v x
  intro ε q
  have z := (bill_decay (zero_le_one.trans k) 2).const_mul 3
  rw [mul_zero] at z
  filter_upwards [eventually_ge_atTop (5:ℕ),z.eventually (gt_mem_nhds q)] with n y u
  filter_upwards [o,fits_late e v b.1 n] with i d m
  exact (d.all_boxes y (m 0) (m 1) (m 2)).trans_lt u

theorem joint_all (s : Scalar l 1) (p : Fin m → Label) (h : Function.Injective ξ)
    (v : Tendsto (fun i => (O i).grid.a) φ (𝓝 0))
    (x : Tendsto (fun i => sites (O i)) φ (𝓝 ξ)) (e : Escape φ (sizesOf O)) :
    Tendsto (fun i => Torus.reading 1 l p (O i)) φ (𝓝 (plane l ⟨p,ξ⟩)) := by
  let b := offset ⟨p,ξ⟩
  have a := moved (P:=⟨p,ξ⟩) h
  have t := translated_track v x (f:=b) a.2
  have u := joint_nat_all s a v t e
  rw [plane_translate l (P:=⟨p,ξ⟩) h b]
  exact u.congr' ((moved_nonnegative v x (f:=b) a.2).mono fun i r =>
    (match_observation l p (O i) b r).symm)

#print axioms fits_late
#print axioms joint_nat_all
#print axioms joint_all

end YMCS.Marked.InfiniteBox.Discrete
