import TimeRoomSlide
import RegulatedChoice

/-!
# A diagonal argument for continuity of all physical responses
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder.Motion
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

open Stress.Time (anchored Units Reflected kernel)
variable {ρ : ℂ → ℝ} {j : ℕ} {D₁ : Mesh 1 → ℕ}
variable {π₀ : ℂ →L[ℝ] ℝ}
variable {E : Coordinates m} {R : Beam}

open Interior
open Response (curve)
variable {I : Type} {φ : Filter I} {U₁ V₁ T₁ : I → ℝ}
variable {p₀ : Fin m → Label} {ξ : I → Fin m → Period} {τ : Fin m → Period}

lemma select (k : ℕ → Mesh 1 → Prop) (e : ∀ n, ∀ᶠ w in BoxControl.fine, k n w) :
    ∃ N : Mesh 1 → ℕ, Tendsto N BoxControl.fine atTop ∧
      ∀ᶠ w in BoxControl.fine, k (N w) w := by
  let N := fun w => Nat.findGreatest (fun n => k n w) (trials w)
  refine ⟨N,tendsto_atTop.mpr fun n => ?_,?_⟩
  · filter_upwards [trials_grow.eventually (eventually_ge_atTop n),e n] with w b y
    exact Nat.le_findGreatest b y
  filter_upwards [e 0] with w y
  exact Nat.findGreatest_spec (P:=fun n => k n w) (Nat.zero_le (trials w)) y

theorem diagonal [φ.IsCountablyGenerated] {v : I → Mesh 1 → ℝ} {f : I → ℝ}
    (e : ∀ᶠ i in φ, Tendsto (v i) BoxControl.fine (𝓝 (f i)))
    (b : ∀ k : Mesh 1 → I, Tendsto k BoxControl.fine φ →
      Tendsto (fun w => v (k w) w) BoxControl.fine (𝓝 z)) :
    Tendsto f φ (𝓝 z) := by
  haveI := BoxControl.fine_live
  apply Metric.tendsto_nhds.mpr
  intro ε p
  by_contra h
  have c : ∃ᶠ i in φ, ε ≤ dist (f i) z := by
    intro d
    exact h (d.mono fun _ t => lt_of_not_ge t)
  obtain ⟨s,a,y⟩ := exists_seq_forall_of_frequently (c.and_eventually e)
  have j (n : ℕ) : ∀ᶠ w in BoxControl.fine, ε/2 < dist (v (s n) w) z :=
    ((y n).2.dist tendsto_const_nhds).eventually
      (lt_mem_nhds (lt_of_lt_of_le (by linarith : ε/2 < ε) (y n).1))
  obtain ⟨N,q,r⟩ := select _ j
  obtain ⟨_,d,g⟩ := (r.and (Metric.tendsto_nhds.mp (b (s ∘ N) (a.comp q)) _ (by
    linarith : 0 < ε/2))).exists
  exact d.not_ge g.le

#print axioms select
#print axioms diagonal

end YMCS.Marked.InfiniteBox.Cylinder.Motion
