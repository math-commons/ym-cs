import WilsonSpaceCompactSharp
/-!
# Uniform convergence with one regular label and saturation on the diagonal
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {a : ℕ → ℕ}
    {t θ : ℝ} {x : ℕ → ℤ}

variable {L : ℕ → ℕ → ℕ} {F : ∀ i, ℕ → Plane.Base (N i) → ℂ}
    {p q : ℕ} {s : ℝ} {y : ℕ → ℤ}


variable {W : ℕ → ℕ → ℝ → ℂ}

variable {R : Responses} (u : TorusLimit N b k L θ R)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {φ : Point → E} (r : Represents (shelf R) u.positive u.time φ)

variable [CompleteSpace E]

variable (m : RefinesSpace N)

variable (w : Records N b k (sidesWithPoint L) (weightsWithPoint N) W)
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    {ψ : Point → D} {g : JointPositive W} {c : ∀ p q, ContinuousOn (W p q) (Set.Ioo 0 1)}
    (z : Represents W g c ψ)

variable {n : ℕ} {a₀ c₀ : Date}


include r m w z

theorem uniform_if_regular (lt : θ < 1) (p q : ℕ)
    (g₀ : regular N b k (fun i => L i p) θ ∨ regular N b k (fun i => L i q) θ)
    {I : Set Date} (h : IsCompact I) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ i in atTop, ∀ s ∈ I, ∀ t ∈ I, ∀ v y : Plane.Base (N i),
      dist (plate N b k L p q i (slotAt (span N) ((s.val+t.val)/2) i) v y)
        (smoothPart u r m w z p q s t (chart _ (v-y))) ≤ ε := by
  filter_upwards [uniform_sharp u r m w z p q h e] with i d
  intro s a t b v y
  have n : missing u r w z p q s t = 0 := by
    rcases g₀ with f|f
    · simp [missing,(sharp_retention u r m w z lt p t).mp f]
    simp [missing,(sharp_retention u r m w z lt q s).mp f]
  simpa only [n,zero_add] using d s a t b v y

theorem sharp_saturation (p : ℕ) (t : Date) (h : Near (span N) atTop x t.val) :
    Tendsto (fun i => dist (plate N b k L p p i (x i) 0 0)
      (smoothPart u r m w z p p t t 0)) atTop (𝓝 (‖residual u r w z p t‖^2)) := by
  have a : Tendsto (fun i => plate N b k L p p i (x i) 0 0) atTop
      (𝓝 (W (2*p) (2*p) t.val - 1)) := by
    refine ((w (2*p) (2*p) _ t.2 _ h).sub_const 1).congr fun i => ?_
    rw [anchor_origin,anchor_plane,sub_zero]
  have j := a.dist (tendsto_const_nhds (x:=smoothPart u r m w z p p t t 0))
  have b := z.packet_pair (p:=2*p) (q:=2*p) t.2 t.2
  rw [show (t.val+t.val)/2=t.val by ring] at b
  have o : dist (W (2*p) (2*p) t.val - 1) (smoothPart u r m w z p p t t 0) =
      ‖residual u r w z p t‖^2 := by
    rw [smoothPart,neg_zero,group_zero,← b,inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K,dist_eq_norm,RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow,← Complex.ofReal_pow,
      ← Complex.ofReal_sub,z.packet_square t.2,← budget_split u r w z p t,
      add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  rw [o] at j
  exact j

#print axioms uniform_if_regular
#print axioms sharp_saturation
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
