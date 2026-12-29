import MarkedRate

/-!
# The same positive physical rate for energy decay and removal of the time circle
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

variable {ι : Type} [Fintype ι]
open scoped InnerProductSpace ENNReal
open Stress (unitWeight heatMass unit_bounds heat_mass_sum)
variable {R Q : ℝ} {g : ℝ → ℂ}

theorem Expansion.full_rate {h : HeatList f W} {p : 0 < R}
    (a : Expansion h p g K) (e : Stress.Edge W d) (v : Stress.Beyond W μ)
    {c₀ : ℂ} (b : Tendsto g atTop (𝓝 c₀)) :
    ∀ᶠ T in atTop, dist (g T) c₀ ≤
      (√(|K| * Stress.effective f 1 * exp (μ*(R+1))) +
        exp μ * Stress.effective f 1 * ‖c₀‖) * exp (-μ*T) := by
  obtain ⟨y,_,_,t⟩ := a.cylinder_value e b
  filter_upwards [eventually_gt_atTop R,eventually_gt_atTop 1] with T q u
  rw [add_mul]
  exact (unweight h e v u).trans (add_le_add (weighted_error h e v
    (by linarith : 1 < 2*T-R) (t T q).2) le_rfl)

theorem full_returns (j : Replicas.Profile l Z₀)
    (h : HeatList (fun t => Stress.rect Z₀ t X Y) W) (x : 0 < X) (y : 0 < Y)
    (v : Stress.Beyond W μ) : Returns l X Y μ := by
  intro m P r
  have b := tends l x y r
  obtain ⟨d,e⟩ := Stress.edge_exists h
  obtain ⟨n,q,t⟩ := (marked_expansion j h x y r).exists
  have w := t.full_rate e v b
  have u : 0 < Stress.effective (fun t => Stress.rect Z₀ t X Y) 1 := exp_pos _
  refine ⟨b,_,?_,w⟩
  positivity

theorem cylinder_full (l : ℕ) (S : Base) :
    Constructed S l ∧ ∃ μ, 0 < μ ∧ Returns l S.x S.y μ ∧ Decay S l μ ∧ Gapped S l μ := by
  obtain ⟨Z₀,h,j⟩ := Stress.actual (l:ℤ)
  obtain ⟨W,b⟩ := h.trace.lists S.px S.py
  obtain ⟨μ,u,v⟩ := Stress.positive_separation b
  exact ⟨construct S l,_,u,full_returns j b S.px S.py v,(from_spectrum (S:=S) j b u v).2⟩

#print axioms Expansion.full_rate
#print axioms full_returns
#print axioms cylinder_full

end YMCS.Marked.InfiniteBox.Cylinder
