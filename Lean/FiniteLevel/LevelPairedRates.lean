import LevelPairedScale
/-!
# One lower inverse coupling for every depth and every cut density below the pair
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal

open SiteCut (Place)
variable {l : ℕ+} {M : Shape} {β r q a s p α t δ w : ℝ}
variable {P : Plan l 1} {m n : ℕ} {k : ℕ} {D θ σ : ℝ} {g : Grid D θ k l.val} {R : Shape3} {d b : ℝ}
  {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M} {I : Laws M}

variable {V c B : ℝ} {j : ℕ}

structure PairRate (l : ℕ+) (k m : ℕ) (r V B c : ℝ) : Prop where
  pos : 0 < c
  high : 1 ≤ B
  sum : ∀ β, B ≤ β → log 3 ≤ c*β
  tail : ∀ {M : Shape} {β : ℝ}, MeshBound m V B M β → ∀ n : ℕ, ∀ I : Laws M,
    Major I (observed l 1 k n β M) →
    outside r I ≤ decay (2*c) β * (origin l n M β (↑(2*k:ℕ))).mass
  noise : ∀ {M : Shape} {β : ℝ}, MeshBound m V B M β →
    (Noise.law M β).real (failure M r) ≤ decay (2*c) β

theorem rates (h : FixedFaces l k m α r) (ha : 0 < α) (hr : 0 < r) (hv : 0 < V) :
    ∃ B c, PairRate l k m r V B c := by
  let c := min (α*r/8) (r/8)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨B,f⟩ := eventually_atTop.1 ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop (log 3/c)).and ((from_faces h hr).and
      ((SiteCut.Positive.space hv (mul_pos ha hr)).and (Noise.rare hr hv)))))
  refine ⟨B,c,hc,(f B le_rfl).1,fun β z => (div_le_iff₀' hc).mp (f β z).2.1,?_,?_⟩
  · intro M β mesh n I y
    obtain ⟨i,_,e,v,_⟩ := f β mesh.floor
    have d := e n M mesh.tall I y
    refine d.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => norm_nonneg _))
    have z : 3*Forest.count M ≤ exp (β*(α*r)/4) :=
      mesh.price.trans (by linarith only [v,show 0 ≤ V*β^3 by positivity])
    refine (mul_le_mul_of_nonneg_right z (exp_pos _).le).trans ?_
    rw [← Real.exp_add,decay,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right (show c ≤ α*r/8 from min_le_left _ _)
      (zero_le_one.trans i)]
  · intro M β mesh
    obtain ⟨i,_,_,_,e⟩ := f β mesh.floor
    refine (e M (by rw [count_link]; exact mesh.price)).trans ?_
    rw [decay,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right (show c ≤ r/8 from min_le_right _ _)
      (zero_le_one.trans i)]

#print axioms rates

end YMCS.Level.PureGuard
