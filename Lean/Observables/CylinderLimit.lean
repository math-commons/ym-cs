import CylinderConvergence

/-!
# Remove the time period for every separated clover product at fixed spatial size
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

def limit (l : ℕ) (X Y : ℝ) (P : Plan m) := limUnder atTop (torus l X Y P)

def Returns (l : ℕ) (X Y μ : ℝ) :=
  ∀ {m : ℕ} (P : Plan m), Separated X Y P →
    Tendsto (torus l X Y P) atTop (𝓝 (limit l X Y P)) ∧
    ∃ K, 0 ≤ K ∧ ∀ᶠ T in atTop,
      dist (torus l X Y P T) (limit l X Y P) ≤ K*exp (-μ*T)

def spatial (h : 0 < X) : Beam := LengthChange.regular (D:=id) BoxControl.shrinks h

theorem Cooling.returns (h : Cooling Z₀ X Y z d μ C) (j : Replicas.Profile l Z₀)
    (x : 0 < X) (y : 0 < Y) (p : 0 < d) (v : 0 < μ) (b : 0 < C) :
    Returns l X Y (μ/2) := by
  intro m P r
  obtain ⟨K,a,w⟩ := Cooling.anchors (A:=spatial x) (B:=spatial y) h j p v b r.moved
  have c := w.converges (half_pos v)
  have e : torus l X Y (shift P (offset P)) =ᶠ[atTop] torus l X Y P :=
    (r.clear x y).mono fun _ i => (translation l i _).symm
  have q := c.congr' e
  obtain ⟨H,s,t⟩ := w.bound (half_pos v) a
  unfold limit
  rw [q.limUnder_eq]
  refine ⟨q,H,s,?_⟩
  filter_upwards [t,e] with T o m
  rw [← m]
  exact o

/-- No large-area thermal hypothesis. The rate is shared by all finite words. -/
theorem fixed_space (l : ℕ) (x : 0 < X) (y : 0 < Y) :
    ∃ μ, 0 < μ ∧ Returns l X Y μ := by
  obtain ⟨Z₀,h,j⟩ := Stress.actual (l:ℤ)
  obtain ⟨z,d,μ,C,p,v,b,w⟩ := cooling h x y
  exact ⟨_,half_pos v,w.returns j x y p v b⟩

theorem tends (l : ℕ) (x : 0 < X) (y : 0 < Y) (p : Separated X Y P) :
    Tendsto (torus l X Y P) atTop (𝓝 (limit l X Y P)) :=
  ((fixed_space l x y).choose_spec.2 P p).1

theorem invariant (l : ℕ) (x : 0 < X) (y : 0 < Y) (h : Separated X Y P) (b : Period) :
    limit l X Y P = limit l X Y (shift P b) :=
  tendsto_nhds_unique ((tends l x y h).congr' ((h.clear x y).mono fun _ i => translation l i b))
    (tends l x y (h.translate b))

#print axioms Cooling.returns
#print axioms fixed_space
#print axioms tends
#print axioms invariant

end YMCS.Marked.InfiniteBox.Cylinder
