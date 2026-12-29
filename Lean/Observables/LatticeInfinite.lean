import LatticeSelect

/-!
# The infinite lattice limit at a fixed cutoff with one verified start box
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

def thermodynamic (w : Mesh 1) (l : ℕ) (P : Pattern m) :=
  limUnder atTop (fun n => valueAt w l P n n n)

lemma outer_same (q : d ≤ n) : Outer 1 d n n n :=
  ⟨n,q,le_rfl,le_rfl,le_rfl,by simp,by simp⟩

theorem StartBox.cubes (h : StartBox w l P r H) :
    Tendsto (fun n => valueAt w l P n n n) atTop (𝓝 (thermodynamic w l P)) := by
  have u : CauchySeq (fun n => valueAt w l P n n n) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε e
    obtain ⟨i,g,v⟩ := (late_bill h.enough (half_pos e) (le_refl (1:ℝ))).exists
    refine ⟨scale r i,fun a x b y => ?_⟩
    have z := (h.outer g (outer_same x)).trans_lt v
    have t := (h.outer g (outer_same y)).trans_lt v
    rw [dist_comm] at t
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add z t).trans_le (add_halves ε).le)
  obtain ⟨z,t⟩ := cauchySeq_tendsto_of_complete u
  rwa [thermodynamic,t.limUnder_eq]

theorem StartBox.close (h : StartBox w l P r H) (g : Cheap (2*1) i) :
    dist (thermodynamic w l P) (onCube w l P r i) ≤ 2*bill H (2*1) i := by
  apply le_of_tendsto (h.cubes.dist tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop (scale r i)] with n q
  exact h.outer g (outer_same q)

theorem StartBox.limit (h : StartBox w l P r H)
    {a b c : ι → ℕ} (k : 1 ≤ K) (e : ∀ n, ∀ᶠ j in φ, Outer K n (a j) (b j) (c j)) :
    Tendsto (fun j => valueAt w l P (a j) (b j) (c j)) φ (𝓝 (thermodynamic w l P)) := by
  refine Metric.tendsto_nhds.mpr fun ε u => ?_
  obtain ⟨i,⟨g,v⟩,q,z⟩ := ((late_bill h.enough (half_pos u) k).and
    (late_bill h.enough (half_pos u) (le_refl (1:ℝ)))).exists
  have t := (h.close q).trans_lt z
  rw [dist_comm] at t
  filter_upwards [e (scale r i)] with j y
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add ((h.outer g y).trans_lt v) t).trans_le (add_halves ε).le)

#print axioms outer_same
#print axioms StartBox.cubes
#print axioms StartBox.close
#print axioms StartBox.limit

end YMCS.Marked.InfiniteBox.Discrete
