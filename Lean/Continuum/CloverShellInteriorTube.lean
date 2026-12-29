import CloverShellInteriorNoise
/-! A common interval controls the faces on both grids and the predictor error at every integration. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}
variable {A : Channel N M} {t : ℝ} {u v : Field N → ℝ}
open Unpaired
variable {q : Mesh 1} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q R₂ : ι → Mesh 1}
variable {m₀ : ℕ+} {B C E K₀ σ D₀ V ρ : ℝ}
open Torus.ObservationGrid (Recipe)
variable {Z₁ Z₂ : ℂ} {j : ℕ} {s : Mesh 1}
variable {A₁ : Channel q.sides M} {A₂ : Channel s.sides M}
variable {T₁ : Field q.sides → ℂ} {T₂ : Field s.sides → ℂ}
variable {d : ℝ} {u₀ : Comparison.Budget}
variable {θ : ℝ} {o : Mesh 1}
variable {H₀ : ℕ} {P₀ : ℝ}
variable {p₀ : Setup l τ 0} {X : Samples n}
open Real
variable {P : ℝ}

def Tube (p : Setup l τ k) (m₀ : ℕ+) (P F : ℝ) (M : Shape) :=
  Light p m₀ (P+1) F M ∧ 3 ≤ F ∧ ∃ V : ℝ, Forest.count M ≤ V*F^3 ∧
    ∀ B ≥ F, ∀ N, Forest.count N ≤ V*B^3 →
      Forest.noiseCost N (B/τ) (radius B) ≤ exp (-((P+1)*log B))

lemma FaceRange.tube (r : Regime p m₀ ρ) (z : FaceRange p m₀ ρ) (d : 1 ≤ P) (w : L ∈ sizes) :
    ∀ᶠ o : Mesh 1 in approach thermalNode L, Tube p m₀ P (beta 1 o.a) o.sides := by
  have x : Tendsto (id : Mesh 1 → Mesh 1) (approach thermalNode L)
      (approach thermalNode L) := tendsto_id
  obtain ⟨V,g⟩ := exists_gt (boxRatio L)
  obtain ⟨b,h⟩ := eventually_atTop.mp (pay_noise r.heat V (P+1))
  have t := large_beta (spacing L)
  filter_upwards [z.light r (by linarith only [d] : 0 < P+1) w,
    (ratio_limit x).eventually (gt_mem_nhds g),
    t.eventually (eventually_ge_atTop 3),t.eventually (eventually_ge_atTop b)]
    with o y a u e
  exact ⟨y,u,V,(div_le_iff₀ (pow_pos (beta_pos o) _)).mp a.le,fun B j => h B (e.trans j)⟩

lemma Tube.back (x : Tube p m₀ P F M) (hl : 2 ≤ l.val) :
    Tube p m₀ P (l.val*F) (Torus.Cells.fine l M) := by
  obtain ⟨t,a,V,size,k⟩ := x
  have b := fine_scale l t.start
  refine ⟨t.back hl,a.trans b,V,?_,fun B g => k B (b.trans g)⟩
  rw [Forest.count_dilation,mul_pow]
  exact (mul_le_mul_of_nonneg_left size (by positivity : (0:ℝ) ≤ (l.val:ℝ)^3)).trans_eq
    (by ring)

lemma Tube.pay (x : Tube p m₀ P F M) :
    exp (-((P+1)*log F)) + exp (-((P+1)*log F)) + Forest.noiseCost M (F/τ) (radius F) ≤
      exp (-(P*log F)) := by
  obtain ⟨t,b,_,size,k⟩ := x
  have u := k F le_rfl M size
  refine le_trans ?_ (le_of_eq (show exp (log F) * exp (-((P+1)*log F)) = exp (-(P*log F)) by
    rw [← exp_add]; congr 1; ring))
  rw [exp_log (zero_lt_one.trans t.start)]
  linarith only [u,mul_le_mul_of_nonneg_right b (exp_pos (-((P+1)*log F))).le]

end MarkFlow

end YMCS.Marked.Shell
end
