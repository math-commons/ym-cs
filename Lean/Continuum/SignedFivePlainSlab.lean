import SignedFivePlainPrice
/-! A mark with no alarm receives a temporary scalar coefficient. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {ι : Type} {S A B : Finset ι} {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

open MarkFlow Real
variable {D : ℝ}

lemma expand_uniform (p : 0 ≤ D) (b : ∀ U, f.f U ≤ D^(r+1)) (i : ℕ) (U : Input) :
    (expand r 2 i f).f U ≤ D^(span r i) := by
  simp only [expand]
  refine le_trans (prod_le_prod (s:=range i)
    (fun x _ => mul_nonneg (f.pos (view r x false 2 U)) (f.pos (view r x true 2 U)))
    (fun _ _ => mul_le_mul (b _) (b _) (f.pos _) (by positivity))) ?_
  rw [prod_const,card_range,← sq,← pow_mul,← pow_mul,span,
    show (r+1)*(2*i) = 2*i*(r+1) by ring]

lemma plain_bill (p : Fund k q) (d : Affordable k q) (b : block r 2 f)
    (h : 4*(r+1) ≤ lengthT q) (v : ∀ U, f.f U ≤ (q.a^(j+2))^(r+1)) :
    Stitched k q j r f (r+1) 0 := by
  obtain ⟨i,a,e⟩ := fits_repeat q h
  have g := q.pos
  let Q := adjusted q (span r (times q r)) a
  refine .paid b (prepay p b i e ((small_read Q k (by positivity)
    (expand_uniform (pow_pos g _).le v _)).trans ?_))
  rw [pow_succ q.a (j+1),mul_pow,mul_assoc]
  exact mul_le_of_le_one_right (by positivity) (d _ _ a e)

end YMCS.Marked.Shell.LocalPhase
end
