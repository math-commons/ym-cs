import TimeInsertion

/-!
# Uniform linearization from moving one-coordinate derivatives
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

lemma tangent {f : I → ℝ → ℝ} {D : I × ℝ → ℝ}
    (g : ∀ᶠ b in φ ×ˢ 𝓝 (0:ℝ), HasDerivAt (f b.1) (D b) b.2)
    (y : Tendsto D (φ ×ˢ 𝓝 (0:ℝ)) (𝓝 z)) (v : Tendsto d φ (𝓝 0)) :
    (fun i => f i (d i) - f i 0 - z * d i) =o[φ] d := by
  apply isLittleO_iff.mpr
  intro ε h
  obtain ⟨_,a,_,b,r⟩ := eventually_prod_iff.mp (g.and (Metric.tendsto_nhds.mp y ε h))
  obtain ⟨δ,q,u⟩ := Metric.mem_nhds_iff.mp b
  filter_upwards [a,v.eventually (Metric.ball_mem_nhds 0 q)] with i p s
  let F (x : ℝ) := f i x - z*x
  have e (x : ℝ) (m : x ∈ Metric.ball (0:ℝ) δ) : HasDerivAt F (D (i,x) - z) x := by
    have j := (r p (u m)).1
    have k := j.sub ((hasDerivAt_id' x).const_mul z)
    rw [mul_one] at k
    exact k
  have w := (convex_ball (0:ℝ) δ).norm_image_sub_le_of_norm_deriv_le
    (fun x m => (e x m).differentiableAt) (C:=ε)
    (fun x m => by
      rw [(e x m).deriv,← dist_eq_norm]
      exact (r p (u m)).2.le)
    (Metric.mem_ball_self q) s
  simpa only [F,mul_zero,sub_zero,sub_right_comm (f i (d i))] using w

#print axioms tangent

end YMCS.Marked.InfiniteBox.Cylinder.Motion
