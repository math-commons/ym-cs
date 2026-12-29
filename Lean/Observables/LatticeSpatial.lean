import LatticeReading

/-!
# Physical box conditions allow the time period to grow without an upper bound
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

def Spatial (φ : Filter ι) (D₀ : ι → Period) :=
  ∃ (S : ι → ℝ) (K : ℝ), 1 ≤ K ∧ Tendsto S φ atTop ∧
    ∀ᶠ i in φ, (∀ k, S i ≤ D₀ i k) ∧ D₀ i 0 ≤ K * S i ∧ D₀ i 1 ≤ K * S i

lemma spatial_of_comparable (h : Comparable φ D₀) : Spatial φ D₀ := by
  obtain ⟨S,M,_,t,e⟩ := h
  refine ⟨S,max 1 M,le_max_left _ _,t,?_⟩
  filter_upwards [e,t.eventually (eventually_ge_atTop 0)] with i v p
  have a := mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) M) p
  exact ⟨fun k => (v k).1,(v 0).2.trans a,(v 1).2.trans a⟩

def shortest (w : Mesh 1) := min (number w 0) (min (number w 1) (number w 2))

lemma short_min (w : Mesh 1) (x : ℝ) (h : ∀ k, x ≤ lengths w k) :
    x ≤ w.a * shortest w := by
  unfold shortest
  rcases min_choice (number w 0) (min (number w 1) (number w 2)) with a|a
  · rw [a]
    exact h 0
  rw [a]
  rcases min_choice (number w 1) (number w 2) with b|b
  · rw [b]
    exact h 1
  rw [b]
  exact h 2

lemma outer_length (w : Mesh 1) (u : 0 ≤ K) (b : ∀ k, L ≤ lengths w k)
    (x : lengths w 0 ≤ K*L) (y : lengths w 1 ≤ K*L) :
    Outer K (shortest w) (number w 0) (number w 1) (number w 2) := by
  have q := mul_le_mul_of_nonneg_left (short_min w L b) u
  rw [mul_left_comm] at q
  refine ⟨_,le_rfl,min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _),?_,?_⟩
  · exact (mul_le_mul_iff_right₀ w.pos).mp (x.trans q)
  exact (mul_le_mul_iff_right₀ w.pos).mp (y.trans q)

lemma Spatial.expands (g : Spatial φ (fun i => lengths (G i))) :
    Expands G φ (fun i => number (G i) 0) (fun i => number (G i) 1)
      (fun i => number (G i) 2) := by
  obtain ⟨S,K,b,h,q⟩ := g
  refine ⟨fun i => shortest (G i),K,b,?_,?_⟩
  · exact tendsto_atTop_mono' _ (q.mono fun i v => short_min (G i) _ v.1) h
  exact q.mono fun i v => outer_length (G i) (zero_le_one.trans b) v.1 v.2.1 v.2.2

#print axioms spatial_of_comparable
#print axioms short_min
#print axioms outer_length
#print axioms Spatial.expands

end YMCS.Marked.InfiniteBox.Discrete
