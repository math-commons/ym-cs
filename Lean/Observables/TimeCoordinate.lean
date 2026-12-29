import TimeSmoothCut

/-!
# First-order error at one cut with all coordinates drifting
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
variable {S : Fin m → Bool} {d : I → ℝ}

variable {b₀ : Fin m → ℤ} {o : Fin m}

open Asymptotics

lemma group_add (P : Plan m) (S : Fin m → Bool) (u v : ℝ) :
    group (group P S u) S v = group P S (u+v) := by
  simp only [group]
  congr 1
  funext j k
  split <;> simp [add_assoc]

lemma Cuts.at_time (a : Cuts X Y T (group P S u) S b₀)
    (l : ℕ) (p : ∀ z, |π₀ z| ≤ ‖z‖) :
    HasDerivAt (fun t => curve π₀ l X Y (group P S t) T)
      (speed π₀ l X Y T (group P S u) S) u := by
  have y := a.derivative l p
  unfold speed
  rw [y.deriv]
  rw [hasDerivAt_iff_tendsto_slope_zero] at y ⊢
  simpa only [zero_add,group_add,group_zero] using y

set_option maxHeartbeats 600000 in
lemma Cuts.estimate [φ.IsCountablyGenerated] (h : Cuts X Y T ⟨p₀,τ⟩ S b₀)
    (l : ℕ) (p : ∀ z, |π₀ z| ≤ ‖z‖)
    (e : ∀ j k, Tendsto (fun i => ξ i j k) φ (𝓝 (τ j k))) (v : Tendsto d φ (𝓝 0)) :
    (fun i => curve π₀ l X Y (group ⟨p₀,ξ i⟩ S (d i)) T - curve π₀ l X Y ⟨p₀,ξ i⟩ T -
      speed π₀ l X Y T ⟨p₀,τ⟩ S * d i) =o[φ] d := by
  let F (b : I × ℝ) := (group ⟨p₀,ξ b.1⟩ S b.2).pos
  have q (j k) : Tendsto (fun b => F b j k) (φ ×ˢ 𝓝 (0:ℝ)) (𝓝 (τ j k)) := by
    have g := group_motion (φ:=φ ×ˢ 𝓝 (0:ℝ)) (ξ:=fun b => ξ b.1) (T₁:=Prod.snd)
      p₀ S (fun j k => (e j k).comp tendsto_fst) tendsto_snd j k
    rw [group_zero] at g
    exact g
  obtain ⟨r,y⟩ := h.smooth (ξ:=F) l p tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds q
  have g : ∀ᶠ b in φ ×ˢ 𝓝 (0:ℝ),
      HasDerivAt (fun t => curve π₀ l X Y (group ⟨p₀,ξ b.1⟩ S t) T)
        (speed π₀ l X Y T ⟨p₀,F b⟩ S) b.2 := by
    filter_upwards [r] with b a
    exact Cuts.at_time (P:=⟨p₀,ξ b.1⟩) (u:=b.2) a l p
  have w := tangent (f:=fun i t => curve π₀ l X Y (group ⟨p₀,ξ i⟩ S t) T) g y v
  simpa only [group_zero] using w

#print axioms group_add
#print axioms Cuts.at_time
#print axioms Cuts.estimate

end YMCS.Marked.InfiniteBox.Cylinder.Motion
