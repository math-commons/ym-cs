import MultipleReach

/-!
# Multiplication in the joint limit of stationary vectors and approximate transfer values
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Multiples
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {sites : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open Space
open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {ι : Type} [Fintype ι] {x y : StateWord}

open CrossTrace (Grid Tests Probe Cross earlyPart latePart duo prob)
variable {u v w₀ : ℕ} {β : ℝ}
variable {W Z : Fin m → StateWord} {M : Grid m}

open FourStrip
open SpectralPair (Approx Essential)
variable {x' y' z' q : StateWord} {t₀ : ℝ≥0}
variable [CompleteSpace E]
variable {X₁ X₂ Y₁ Y₂ : Packet}
variable {R₀ : E →L[ℂ] E →L[ℂ] E} {b₀ a₀ v₀ : E}
open SpectralPair (deviation)
variable {α β₀ δ ε : ℝ} {f₁ f₂ : ℕ → Packet}

lemma follow {V : Type} [MetricSpace V] {x y : ℕ → V} {z : V}
    (h : Tendsto y atTop (𝓝 z)) (d : ∀ n, dist (x n) (y n) < slack n) :
    Tendsto x atTop (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [vanishes.eventually (gt_mem_nhds (half_pos e)),
    Metric.tendsto_nhds.mp h _ (half_pos e)] with n a b
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add ((d n).trans a) b).trans_eq (add_halves _))

lemma RealizesAt.cost (g : Theory l A φ) (h : RealizesAt A φ t₀ α a₀ f₁)
    (v : RealizesAt A φ t₀ β₀ b₀ f₂) (K : ℝ) :
    Tendsto (fun i => Multiples.cost A φ K t₀ α β₀ (f₁ i) (f₂ i) (slack i)) atTop (𝓝 0) := by
  have z := (((h.small.const_mul K).mul (v.norm g)).add vanishes).add
    (((((h.norm g).const_mul K).mul v.small).add vanishes).const_mul |α|)
  simp only [mul_zero,zero_mul,add_zero] at z
  exact z

theorem Reaches.mul (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (u : Reaches A φ t₀ α a₀) (v : Reaches A φ t₀ β₀ b₀) :
    Reaches A φ t₀ (α*β₀) (R₀ a₀ b₀) := by
  obtain ⟨K,k⟩ := bounded p g
  obtain ⟨f,u⟩ := u
  obtain ⟨y,v⟩ := v
  choose L j a using fun n => ((Metric.tendsto_nhds.mp (states p g e (f n) (y n)) _
    (slack_pos n)).and (residual p g k t₀ α β₀ (f n) (y n) (slack_pos n))).exists
  refine ⟨fun n => far (L n) (f n) (y n),?_,?_⟩
  · have q : Continuous (fun b : E × E => R₀ b.1 b.2) := by fun_prop
    exact follow ((q.tendsto (a₀,b₀)).comp (u.limit.prodMk_nhds v.limit)) j
  exact squeeze_zero (fun _ => norm_nonneg _) a (u.cost g v K)

theorem powers (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (u : Reaches A φ t₀ α b₀) (i : b₀ ≠ 0) (m : ℕ) :
    SpectralPair.Approx A t₀ (α^(m+1)) := by
  have w (n : ℕ) : Reaches A φ t₀ (α^(n+1)) ((R₀ b₀)^[n+1] (φ empty)) := by
    induction n with
    | zero =>
      rw [zero_add,pow_one,Function.iterate_one,e.unit g u.fixed]
      exact u
    | succ n ih =>
      rw [pow_succ',Function.iterate_succ_apply']
      exact u.mul p g e ih
  exact (w m).approx p g (e.persists g (u.cone p g) u.fixed i m)

#print axioms follow
#print axioms RealizesAt.cost
#print axioms Reaches.mul
#print axioms powers

end YMCS.Marked.InfiniteBox.Multiples
