import TimeBalance

/-!
# First-order variation of the time period with the insertion times drifting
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

lemma vary_limit {F : I → Times m} (P : Plan m) (v : Tendsto F φ (𝓝 0)) (j k) :
    Tendsto (fun i => (vary P (F i)).pos j k) φ (𝓝 (P.pos j k)) := by
  simp only [vary]
  split
  · simpa using (tendsto_pi_nhds.mp v j).const_add (P.pos j k)
  simpa using (tendsto_const_nhds (f:=φ) (x:=P.pos j k))

set_option maxHeartbeats 600000 in
lemma Admissible.linear [φ.IsCountablyGenerated] (a : Admissible X Y T P) (l : ℕ)
    (p : ∀ z, |π₀ z| ≤ ‖z‖) {F : I → Times m}
    (v : Tendsto F φ (𝓝 0)) (r : Tendsto d φ (𝓝 0)) :
    (fun i => curve π₀ l X Y (vary P (F i)) (T + d i) - curve π₀ l X Y (vary P (F i)) T -
      deriv (curve π₀ l X Y P) T * d i) =o[φ] d := by
  let K := φ ×ˢ 𝓝 (0:ℝ)
  let G (b : I × ℝ) := (vary P (F b.1)).pos
  have w := vary_limit (F:=fun b : I × ℝ => F b.1) (φ:=K) P (v.comp tendsto_fst)
  have t : Tendsto (fun b : I × ℝ => T + b.2) K (𝓝 T) := by
    simpa using (show Tendsto Prod.snd K (𝓝 0) from tendsto_snd).const_add T
  have u := a.near (ξ:=G) tendsto_const_nhds tendsto_const_nhds t w
  have y := period_motion (ξ:=G) a p tendsto_const_nhds tendsto_const_nhds t w l
  have h : ∀ᶠ b in K, HasDerivAt (fun x => curve π₀ l X Y (vary P (F b.1)) (T+x))
      (deriv (curve π₀ l X Y (vary P (F b.1))) (T+b.2)) b.2 := by
    filter_upwards [u] with b z
    have B : Admissible X Y (T+b.2) (vary P (F b.1)) := z
    have q := (B.slope l p).comp b.2 ((hasDerivAt_id' b.2).const_add T)
    rw [mul_one] at q
    exact q
  have z := tangent (f:=fun i t => curve π₀ l X Y (vary P (F i)) (T+t)) h y r
  simpa only [add_zero] using z

#print axioms vary_limit
#print axioms Admissible.linear

end YMCS.Marked.InfiniteBox.Cylinder.Motion
