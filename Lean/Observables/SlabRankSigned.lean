import SlabRankIntegral

/-!
# The rank inequality for the signed regulator with no limiting matrix assumed
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Padding
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

variable {δ : ℝ}

lemma unit_subsequence {z : ℕ → Fin m → ℂ} (a : ∀ j, ‖z j‖ = 1) :
    ∃ b : Fin m → ℂ, ‖b‖ = 1 ∧ ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧
      Tendsto (z ∘ u) atTop (𝓝 b) := by
  obtain ⟨b,h,u,g,y⟩ := (isCompact_sphere (0 : Fin m → ℂ) 1).tendsto_subseq
    (x:=z) (fun i => by simpa [Metric.mem_sphere] using a i)
  exact ⟨b,by simpa [Metric.mem_sphere] using h,u,g.tendsto_atTop,y⟩

set_option maxHeartbeats 600000 in
theorem signed_rank (v : 0 ≤ β) (q : 0 < m) (l a b : ℕ) (u : s = r+1+r)
    (e : t = r+1+(r+1+r)) (W : Fin m → Port a b r → ℂ) (c : ∀ i, Continuous (W i))
    (x : ℝ) (y : 0 < δ) :
    SmallTest m δ x (mass β l a b r r) (mass β l a b r s) (mass β l a b s s)
      (fun z => (rawNorm (count a b t t) β l (blend (central e W) z)).re)
      (fun z => (rawNorm (count a b r r) β l (blend W z)).re) := by
  have p := fun j => polynomial_rank v q j l a b u e W c x y
  unfold SmallTest at p
  choose z g h using p
  obtain ⟨d,w,i,k,j⟩ := unit_subsequence g
  refine ⟨d,w,?_⟩
  have a₁ := blend_limit v l (count a b r r) W c k (fun n => g (i n)) j
  have a₂ := blend_limit v l (count a b t t) (central e W) (central_cont e W c) k
    (fun n => g (i n)) j
  have read (r s : ℕ) : Tendsto (fun n => (total (rect a b r s) β (i n) l).re)
      atTop (𝓝 (mass β l a b r s)) :=
    (Complex.continuous_re.tendsto _).comp ((charge_limit v _ _).comp k)
  have t₁ := ((tendsto_const_nhds (x:=(m:ℝ)*x^4)).sub
    (((read r r).pow 2).const_mul (1+δ))).const_mul δ
  have t₂ := ((((read s s).add ((read r r).const_mul (x^2))).const_mul ((m:ℝ)*(1+δ)*2)).mul
    (((read s s).sub ((read r s).const_mul (2*x))).add ((read r r).const_mul (x^2))))
  exact le_of_tendsto_of_tendsto (t₁.mul a₂) (t₂.mul a₁) (.of_forall fun n => h (i n))

#print axioms unit_subsequence
#print axioms signed_rank

end YMCS.Marked.Padding
