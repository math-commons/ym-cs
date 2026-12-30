import WOffsetStrong
/-! The lattice discrepancy annihilates every continuous spatial test. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}

open Profile.Quadrature.Reconstruction
open scoped InnerProductSpace
variable {M : ℕ → Shape} {b₀ : ℕ → ℝ} {θ α γ : ℝ} {u : ℕ → ℤ}
    {v : ∀ i, Plane.Base (M i)}

def probeSum (N : Shape) (F : Area → ℂ) (D : Plane.Base N → ℂ) :=
  ∑ v, F (chart N v) / (Fintype.card (Plane.Base N):ℂ) * D v

def WeakZero (M : ℕ → Shape) (D : ∀ i, Plane.Base (M i) → ℂ) :=
  ∀ F : Area → ℂ, Continuous F →
    Tendsto (fun i => probeSum (M i) F (D i)) atTop (𝓝 0)

variable {D : ∀ i, Plane.Base (M i) → ℂ}

lemma real_probe (b : ∀ f : Bump,
    Tendsto (fun i => ∑ y, (f.price (M i) y:ℂ) * D i y) atTop (𝓝 0))
    (F : Area → ℝ) (c : Continuous F) :
    Tendsto (fun i => probeSum (M i) (fun x => (F x:ℂ)) (D i)) atTop (𝓝 0) := by
  let C : C(Area,ℝ) := ⟨F,c⟩
  let K := ‖C‖+1
  have k₀ : 0 < K := by unfold K; positivity
  have h (x : Area) : |F x| ≤ K := (C.norm_coe_le_norm x).trans (by dsimp [K];linarith)
  let f : Bump := ⟨fun x => (F x+K)/(2*K),
    (c.add continuous_const).div_const _,
    fun x => div_nonneg (by linarith only [(abs_le.mp (h x)).1]) (by positivity),
    fun x => (div_le_one (by positivity)).mpr (by linarith only [(abs_le.mp (h x)).2])⟩
  let j : Bump := ⟨fun _ => 1,continuous_const,fun _ => zero_le_one,fun _ => le_rfl⟩
  have a := ((b f).const_mul (2*(K:ℂ))).sub ((b j).const_mul (K:ℂ))
  simp only [mul_zero,sub_self] at a
  refine a.congr fun i => ?_
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  simp only [f,j,Bump.price,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_natCast,Complex.ofReal_ofNat,Complex.ofReal_one]
  have w : (K:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr k₀.ne'
  field_simp
  ring

theorem TestsAt.residual {G : ∀ i, Plane.Base (M i) → ℂ} {C : Area → ℂ}
    (g : TestsAt M G C) (m : RefinesSpace M) (c : Continuous C) :
    WeakZero M (fun i v => G i v - C (chart _ v)) := by
  let D := fun i (y : Plane.Base (M i)) => G i y-C (chart _ y)
  have b (f : Bump) : Tendsto (fun i => ∑ y, (f.price (M i) y:ℂ) * D i y) atTop (𝓝 0) := by
    have z := (g f).sub (price_quad m c f)
    simpa only [D,mul_sub,sum_sub_distrib,sub_self] using z
  intro F h
  have a := (real_probe b _ (Complex.continuous_re.comp h)).add ((real_probe b _ (Complex.continuous_im.comp h)).mul_const Complex.I)
  rw [zero_mul,add_zero] at a
  refine a.congr fun i => ?_
  simp only [probeSum,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  have w := Complex.re_add_im (F (chart (M i) y))
  dsimp only [D,Function.comp_apply]
  linear_combination (1/(Fintype.card (Plane.Base (M i)):ℂ) * (G i y-C (chart _ y))) * w

#print axioms TestsAt.residual

end YMCS.Torus.WilsonLoop.Time.Separation
