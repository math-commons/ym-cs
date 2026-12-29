import TimeTangent

/-!
# Joint continuity of insertion velocities along moving tori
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

def speed (π₀ : ℂ →L[ℝ] ℝ) (l : ℕ) (X Y T : ℝ) (P : Plan m) (S : Fin m → Bool) :=
  deriv (fun u => curve π₀ l X Y (group P S u) T) 0

lemma wind_limit (p₀ : Fin m → Label) (b₀ : Fin m → ℤ)
    (e : ∀ j k, Tendsto (fun i => ξ i j k) φ (𝓝 (τ j k))) (t : Tendsto T₁ φ (𝓝 T))
    (j : Fin m) (k : Axis) :
    Tendsto (fun i => (wind ⟨p₀,ξ i⟩ b₀ (T₁ i)).pos j k) φ
      (𝓝 ((wind ⟨p₀,τ⟩ b₀ T).pos j k)) := by
  simp only [wind]
  split
  · exact (e j k).add (t.const_mul _)
  exact (e j k).add_const _

lemma group_motion (p₀ : Fin m → Label) (S : Fin m → Bool)
    (e : ∀ j k, Tendsto (fun i => ξ i j k) φ (𝓝 (τ j k))) (t : Tendsto T₁ φ (𝓝 T))
    (j : Fin m) (k : Axis) :
    Tendsto (fun i => (group ⟨p₀,ξ i⟩ S (T₁ i)).pos j k) φ
      (𝓝 ((group ⟨p₀,τ⟩ S T).pos j k)) := by
  simp only [group]
  split
  · exact (e j k).add t
  exact (e j k).add_const _

lemma period_motion [φ.IsCountablyGenerated]
    (a : Admissible X Y T ⟨p₀,τ⟩) (p : ∀ z, |π₀ z| ≤ ‖z‖)
    (x : Tendsto U₁ φ (𝓝 X)) (y : Tendsto V₁ φ (𝓝 Y)) (t : Tendsto T₁ φ (𝓝 T))
    (e : ∀ j k, Tendsto (fun i => ξ i j k) φ (𝓝 (τ j k))) (l : ℕ) :
    Tendsto (fun i => deriv (curve π₀ l (U₁ i) (V₁ i) ⟨p₀,ξ i⟩) (T₁ i))
      φ (𝓝 (deriv (curve π₀ l X Y ⟨p₀,τ⟩) T)) := by
  simpa only [iteratedDeriv_one] using
    continuous_orders a p (a.near x y t e) x y t e l 1

set_option maxHeartbeats 600000 in
theorem Cuts.smooth [φ.IsCountablyGenerated] (h : Cuts X Y T ⟨p₀,τ⟩ S b₀)
    (l : ℕ) (p : ∀ z, |π₀ z| ≤ ‖z‖)
    (x : Tendsto U₁ φ (𝓝 X)) (y : Tendsto V₁ φ (𝓝 Y)) (t : Tendsto T₁ φ (𝓝 T))
    (e : ∀ j k, Tendsto (fun i => ξ i j k) φ (𝓝 (τ j k))) :
    (∀ᶠ i in φ, Cuts (U₁ i) (V₁ i) (T₁ i) ⟨p₀,ξ i⟩ S b₀) ∧
    Tendsto (fun i => speed π₀ l (U₁ i) (V₁ i) (T₁ i) ⟨p₀,ξ i⟩ S)
      φ (𝓝 (speed π₀ l X Y T ⟨p₀,τ⟩ S)) := by
  let F (i : I) := (wind ⟨p₀,ξ i⟩ b₀ (T₁ i)).pos
  let G (i : I) := (group ⟨p₀,F i⟩ S (-T₁ i)).pos
  have u := wind_limit p₀ b₀ e t
  have v := group_motion (ξ:=F) p₀ S u t.neg
  have r : ∀ᶠ i in φ, Cuts (U₁ i) (V₁ i) (T₁ i) ⟨p₀,ξ i⟩ S b₀ :=
    (h.1.near (ξ:=F) x y t u).and (h.2.near (ξ:=G) x y t v)
  refine ⟨r,?_⟩
  have w := (period_motion (ξ:=G) h.2 p x y t v l).sub (period_motion (ξ:=F) h.1 p x y t u l)
  unfold speed
  rw [(h.derivative l p).deriv]
  refine w.congr' ?_
  filter_upwards [r] with i b
  exact (b.derivative l p).deriv.symm

#print axioms wind_limit
#print axioms group_motion
#print axioms period_motion
#print axioms Cuts.smooth

end YMCS.Marked.InfiniteBox.Cylinder.Motion
