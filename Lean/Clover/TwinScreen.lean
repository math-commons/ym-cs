import TwinBare
/-!
# Which observations preserve the reflection comparison
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
open YMCS.Torus
open YMCS.Level.PureGuard.Probe.Replica
variable {N : Shape} {k : ℤ} {β : ℝ} {n : ℕ}

open Vacuum Cells
variable {M L : Shape} {l : ℕ+} {T : Field M → Field N}

def Preserves (T : Field M → Field N) :=
  Continuous T ∧ ∀ c : Cut N, ∃ d : Cut M,
    ∀ B U V, T (d.paste B U V) = c.paste (T B) (T U) (T V)

lemma Preserves.compose {S : Field L → Field M} (h : Preserves T) (p : Preserves S) :
    Preserves (T ∘ S) := by
  refine ⟨h.1.comp p.1,fun c => ?_⟩
  obtain ⟨d,f⟩ := h.2 c
  obtain ⟨e,g⟩ := p.2 d
  exact ⟨e, fun B U V => by simp only [Function.comp_apply,g,f]⟩

def both (T : Field M → Field N) (U : Both M) : Both N := (T U.1,T U.2)

lemma both_cont (t : Continuous T) : Continuous (both T) :=
  (t.comp continuous_fst).prodMk (t.comp continuous_snd)

lemma Preserves.paste (h : Preserves T) (c : Cut N) :
    ∃ d : Cut M, ∀ B U V, both T (splice d B U V) =
      splice c (both T B) (both T U) (both T V) := by
  obtain ⟨d,z⟩ := h.2 c
  exact ⟨d,fun _ _ _ => by simp only [both,splice,z]⟩

variable (D : Factor) (T : Field M → Field N) (β : ℝ)
def tested (s : Pattern N) (A : Both M) : ℂ :=
  ((Torus.gauge β A.1 * Torus.gauge β A.2 * all D s (both T A) : ℝ) : ℂ)

def side (c : Cut N) (d : Cut M) (s : Pattern N) (B U : Both M) : ℂ :=
  ((d.halfWeight true (boltzmann β) (fun _ => true) B.1 U.1 *
    d.halfWeight true (boltzmann β) (fun _ => true) B.2 U.2 * interior D c s (both T U) : ℝ) : ℂ)

lemma tested_cont (t : Continuous T) (s : Pattern N) : Continuous (tested D T β s) :=
  Complex.continuous_ofReal.comp ((((gauge_continuous β).comp continuous_fst).mul
    ((gauge_continuous β).comp continuous_snd)).mul ((all_cont D s).comp (both_cont t)))

lemma side_cont (t : Continuous T) (c : Cut N) (d : Cut M) (s : Pattern N) (B : Both M) :
    Continuous (side D T β c d s B) :=
  Complex.continuous_ofReal.comp ((((d.half_cont true (bcont β) _ B.1).comp
    continuous_fst).mul ((d.half_cont true (bcont β) _ B.2).comp continuous_snd)).mul
      ((inside_cont D c s).comp (both_cont t)))

lemma seam_bound (c : Cut N) (d : Cut M) (s : Pattern N) (B : Both M) :
    ‖((seam d β B * wall D c s (both T B) : ℝ) : ℂ)‖ ≤ seam d β B := by
  have u (W) : 0 ≤ d.seamWeight β W :=
    d.boundary_nn true (a:=boltzmann β) (fun _ => (Real.exp_pos _).le) _ _
  have p : 0 ≤ seam d β B := mul_nonneg (u _) (u _)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg p]
  exact mul_le_of_le_one_right p (on_wall _ _ _ _)

#print axioms Preserves.compose
#print axioms seam_bound

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
