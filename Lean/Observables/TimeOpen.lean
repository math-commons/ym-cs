import TimeMotion

/-!
# The configurations admitting a fixed empty interval are open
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

lemma nonintegral {f : I → ℝ} (a : Tendsto f φ (𝓝 z)) (e : ∀ k : ℤ, z ≠ (k:ℝ)) :
    ∀ᶠ i in φ, ∀ k : ℤ, f i ≠ (k:ℝ) := by
  have u := (Int.floor_le z).lt_of_ne (e _).symm
  filter_upwards [a.eventually (lt_mem_nhds u),a.eventually (gt_mem_nhds
    (Int.lt_floor_add_one z))] with i b c k h
  rw [h] at b c
  have v : ⌊z⌋ < k := by exact_mod_cast b
  have w : k < ⌊z⌋ + 1 := by exact_mod_cast c
  omega

lemma Admissible.near (h : Admissible X Y T ⟨p₀,τ⟩)
    (x : Tendsto U₁ φ (𝓝 X)) (y : Tendsto V₁ φ (𝓝 Y)) (t : Tendsto T₁ φ (𝓝 T))
    (e : ∀ j k, Tendsto (fun i => ξ i j k) φ (𝓝 (τ j k))) :
    ∀ᶠ i in φ, Admissible (U₁ i) (V₁ i) (T₁ i) ⟨p₀,ξ i⟩ := by
  obtain ⟨c,b,d⟩ := h
  have v (k : Axis) :
      Tendsto (fun i => cell (T₁ i) (U₁ i) (V₁ i) k) φ (𝓝 (cell T X Y k)) :=
    tendsto_pi_nhds.mp (Stress.cell_limit t x y) k
  have r : ∀ᶠ i in φ, ∀ k, 0 < cell (T₁ i) (U₁ i) (V₁ i) k :=
    eventually_all.mpr fun k => (v k).eventually (lt_mem_nhds (c.1 k))
  have u : ∀ᶠ i in φ, ∀ j, 0 < ξ i j 2 + b 2 ∧ ξ i j 2 + b 2 < T₁ i :=
    eventually_all.mpr fun j =>
      (((e j 2).add_const _).eventually (lt_mem_nhds (d j).1)).and
        (((e j 2).add_const _).eventually_lt t (d j).2)
  have s : ∀ᶠ i in φ, ∀ j k, j ≠ k → ∃ a, ∀ l : ℤ,
      ξ i j a / cell (T₁ i) (U₁ i) (V₁ i) a -
        ξ i k a / cell (T₁ i) (U₁ i) (V₁ i) a ≠ (l:ℝ) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun k => eventually_all.mpr fun g => ?_
    obtain ⟨a,w⟩ := c.2 j k g
    have z := (c.1 a).ne'
    exact (nonintegral (((e j a).div (v a) z).sub ((e k a).div (v a) z)) w).mono
      fun _ b => ⟨_,b⟩
  filter_upwards [r,u,s] with i o y z
  exact ⟨⟨o,z⟩,b,y⟩

#print axioms nonintegral
#print axioms Admissible.near

end YMCS.Marked.InfiniteBox.Cylinder.Motion
