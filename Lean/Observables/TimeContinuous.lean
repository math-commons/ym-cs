import TimePhysicalLimit

/-!
# Continuity of the full time differential on moving separated tori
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

lemma distinct_near (a : ∀ j, Isolated ⟨p₀,τ⟩ T j) (r : 0 < T)
    (t : Tendsto T₁ φ (𝓝 T)) (e : ∀ j k, Tendsto (fun i => ξ i j k) φ (𝓝 (τ j k))) :
    ∀ᶠ i in φ, ∀ j, Isolated ⟨p₀,ξ i⟩ (T₁ i) j := by
  refine eventually_all.mpr fun j => ?_
  unfold Isolated
  exact eventually_all.mpr fun k => eventually_all.mpr fun h =>
    nonintegral (((e k 2).sub (e j 2)).div t r.ne') (a j k h)

lemma continuous_total [φ.IsCountablyGenerated] (h : Admissible X Y T ⟨p₀,τ⟩)
    (a : ∀ j, Isolated ⟨p₀,τ⟩ T j) (l : ℕ) (p : ∀ z, |π₀ z| ≤ ‖z‖)
    (x : Tendsto U₁ φ (𝓝 X)) (y : Tendsto V₁ φ (𝓝 Y)) (t : Tendsto T₁ φ (𝓝 T))
    (e : ∀ j k, Tendsto (fun i => ξ i j k) φ (𝓝 (τ j k))) :
    Tendsto (fun i => differential π₀ l (U₁ i) (V₁ i) (T₁ i) ⟨p₀,ξ i⟩) φ
      (𝓝 (differential π₀ l X Y T ⟨p₀,τ⟩)) := by
  have v : Continuous (fun D : Times m →L[ℝ] ℝ =>
      D.comp (ContinuousLinearMap.snd ℝ ℝ (Times m))) := by fun_prop
  exact ((period_motion h p x y t e l).smul tendsto_const_nhds).add
    ((v.tendsto _).comp (continuous_gradient h.1 a l p x y t e))

set_option maxHeartbeats 600000 in
theorem continuous_time [φ.IsCountablyGenerated] (c : Clear ⟨p₀,τ⟩ (cell T X Y))
    (a : ∀ j, Isolated ⟨p₀,τ⟩ T j) (l : ℕ) (p : ∀ z, |π₀ z| ≤ ‖z‖)
    (x : Tendsto U₁ φ (𝓝 X)) (y : Tendsto V₁ φ (𝓝 Y)) (t : Tendsto T₁ φ (𝓝 T))
    (e : ∀ j k, Tendsto (fun i => ξ i j k) φ (𝓝 (τ j k))) :
    Tendsto (fun i => fderiv ℝ (fullTime π₀ l (U₁ i) (V₁ i) (T₁ i) ⟨p₀,ξ i⟩) 0) φ
      (𝓝 (fderiv ℝ (fullTime π₀ l X Y T ⟨p₀,τ⟩) 0)) := by
  obtain ⟨b,h⟩ := representatives c
  let F (i : I) := (wind ⟨p₀,ξ i⟩ b (T₁ i)).pos
  have r : 0 < T := c.1 2
  have g := wind_limit p₀ b e t
  have w := continuous_total (ξ:=F) h (fun j => (a j).wind b r) l p x y t g
  have v : Continuous (fun D : ℝ × Times m →L[ℝ] ℝ => D.comp (shear b)) := by fun_prop
  rw [(covariant h a l p).fderiv]
  refine ((v.tendsto _).comp w).congr' ?_
  filter_upwards [h.near (ξ:=F) x y t g,distinct_near a r t e] with i d u
  exact (covariant (b₀:=b) d u l p).fderiv.symm

#print axioms distinct_near
#print axioms continuous_total
#print axioms continuous_time

end YMCS.Marked.InfiniteBox.Cylinder.Motion
