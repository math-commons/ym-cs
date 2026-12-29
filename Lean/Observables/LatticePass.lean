import LatticePrepare

/-!
# Identifying limits by an intermediate physical cube along an arbitrary refining family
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

lemma scale_tracks (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) (u : 0 < L) (j : ℕ) :
    Stress.tracks (fun i => (G i).a) φ (fun i => scale (initial G L i) j) (2^j*L) := by
  have t := Stress.tracks_mul (width_tracks v u) (2^j)
  push_cast at t
  simpa only [scale_eq,mul_comm (2^j)] using t

lemma inside_grow (h : Inside U (fun _ => L)) (j : ℕ) :
    Inside U (fun _ => 2^j*L) := by
  have e := h.1 0
  have v : L ≤ 2^j*L := le_mul_of_one_le_left e.le (one_le_pow₀ (by norm_num))
  exact ⟨fun _ => e.trans_le v,h.2.1,fun x k =>
    ⟨(h.2.2 x k).1,(h.2.2 x k).2.trans_le (by linarith)⟩⟩

lemma intermediate (l : ℕ) (h : Inside ⟨p,ξ⟩ (fun _ => L))
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) (x : TracksNat G φ X ξ) (j : ℕ) :
    Tendsto (fun i => onCube (G i) l ⟨p,X i⟩ (initial G L i) j) φ
      (𝓝 (physical l ⟨p,ξ⟩ (fun _ => 2^j*L))) :=
  fixed_cube l (inside_grow h j) (fun _ => width_large _) v (scale_tracks v (h.1 0) j) x

theorem via_cubes (s : Scalar l r) (h : Inside ⟨p,ξ⟩ (fun _ => L))
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) (x : TracksNat G φ X ξ)
    {F : ι → ℂ} (e : ∀ ε > 0, ∀ᶠ j in atTop, ∀ᶠ i in φ,
      dist (F i) (onCube (G i) l ⟨p,X i⟩ (initial G L i) j) < ε) :
    Tendsto F φ (𝓝 (plane l ⟨p,ξ⟩)) := by
  have y : Comparable atTop (fun j : ℕ => fun _ => 2^j*L) :=
    ⟨fun j => 2^j*L,1,one_pos,
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const (h.1 0),
      Eventually.of_forall fun _ _ => ⟨le_rfl,by simp⟩⟩
  have t := InfiniteBox.limit s h.2.1 y
  refine Metric.tendsto_nhds.mpr fun ε q => ?_
  have b : 0 < ε/3 := by positivity
  obtain ⟨j,m,z⟩ := ((e _ b).and (Metric.tendsto_nhds.mp t _ b)).exists
  filter_upwards [m,Metric.tendsto_nhds.mp (intermediate l h v x j) _ b] with i a c
  have k := (dist_triangle _ _ _).trans_lt (add_lt_add c z)
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add a k).trans_le (by linarith))

#print axioms scale_tracks
#print axioms inside_grow
#print axioms intermediate
#print axioms via_cubes

end YMCS.Marked.InfiniteBox.Discrete
