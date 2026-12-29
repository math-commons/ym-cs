import FiveFit

/-! Passage from the actual regulator to the two diagnostics.
The five mesh choices may have different spacings and independent rounding ties. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ObservationGrid Torus.ShortTrace

variable {g R S t x y : ℝ} {k : ℤ} {P : Period → ℝ} {D : ℕ}

lemma pressure_cancel (P : Period → ℝ) (R z : ℝ) :
    delta (box (slide P z) R) = delta (box P R) ∧
    logB (box (slide P z) R) = logB (box P R) := by
  have q (a b c : ℝ) :
      box (slide P z) R a b c = box P R a b c + a*b*c*R^3*z := by
    change P (cell (a*R) (b*R) (c*R)) + (a*R)*(b*R)*(c*R)*z =
      P (cell (a*R) (b*R) (c*R)) + _
    ring
  simp only [delta,logB,q]
  constructor <;> ring

lemma square_continuous (w : Candidate g k P) (hR : 0 < R) (z : ℝ) :
    ContinuousOn (onSquare (box (slide P z) R)) square := by
  obtain ⟨_,_,_,_,h⟩ := w
  have line (t : ℝ) (ht : 0 < t) :
      ContinuousOn (fun v : ℝ × ℝ => box (slide P z) R t v.1 v.2) square := by
    let L := fun v : ℝ × ℝ => cell (t*R) (v.1*R) (v.2*R)
    have q : Continuous L := by
      apply continuous_pi
      intro j
      fin_cases j
      · exact continuous_fst.mul continuous_const
      · exact continuous_snd.mul continuous_const
      exact continuous_const
    have u := h.1.comp q.continuousOn (show Set.MapsTo L square sizes from
      fun _ a => cell_live (mul_pos ht hR) (mul_pos (pos a.1) hR) (mul_pos (pos a.2) hR))
    exact u.add (show ContinuousOn (fun v => (t*R)*(v.1*R)*(v.2*R)*z) square by fun_prop)
  exact ((continuousOn_const.mul (line 1 one_pos)).sub (line 2 (by norm_num))).rexp

theorem actual_fit (hg : 0 < g) (w : Candidate g k P) (hR : 0 < R) (z : ℝ)
    (p : Small (box P R) D) :
    let F := box (slide P z) R
    ∃ d : ℕ, 0 < d ∧ d ≤ D ∧ ∀ t ∈ band, ∀ x ∈ band, ∀ y ∈ band,
      |F t x y - (log d + (F 1 1 1 - log d)*t*x*y)| ≤ 3440*delta F := by
  apply (actual_trace hg w hR z).uniform_fit (square_continuous w hR z)
  rw [Small,(pressure_cancel P R z).1,(pressure_cancel P R z).2]
  exact p

variable {ι : Type*} {u : Filter ι}

def readLog (g : ℝ) (k : ℤ) (r : Mesh S) := log (partition g k r).re

theorem mesh_log (hg : 0 < g) (w : Candidate g k P) (hS : 0 < S)
    {L : Period} (l : L ∈ sizes) {m : ι → Mesh S}
    (s : Tendsto m u (approach thermalNode L)) :
    Tendsto (fun i => readLog g k (m i)) u (𝓝 (relative P S L)) := by
  obtain ⟨H,r,_⟩ := Descent.unmarked k hS hg
  have d := Complex.continuous_re.continuousAt.tendsto.comp ((r.2 L l).2.comp s)
  rw [← w.compare hg hS r l, Complex.ofReal_re,read_change] at d
  simpa only [log_exp,readLog,Function.comp_def] using d.log (exp_pos _).ne'

abbrev Family (ι : Type*) (S : ℝ) := ℝ → ℝ → ℝ → ι → Mesh S

def measured (g : ℝ) (k : ℤ) (m : Family ι S) (i : ι) : Box :=
  fun t x y => readLog g k (m t x y i)

def tracks (R : ℝ) (u : Filter ι) (m : Family ι S) (t x y : ℝ) :=
  Tendsto (m t x y) u (approach thermalNode (cell (t*R) (x*R) (y*R)))

structure FiveMeshes (R : ℝ) (u : Filter ι) (m : Family ι S) : Prop where
  a : tracks R u m 1 1 1
  b : tracks R u m 1 1 3
  c : tracks R u m 1 3 3
  d : tracks R u m 3 3 3
  e : tracks R u m 2 2 2

theorem mesh_tests (hg : 0 < g) (w : Candidate g k P) (hS : 0 < S)
    (hR : 0 < R) {m : Family ι S} (s : FiveMeshes R u m) :
    Tendsto (fun i => delta (measured g k m i)) u (𝓝 (delta (box P R))) ∧
    Tendsto (fun i => exp (logB (measured g k m i))) u (𝓝 (exp (logB (box P R)))) := by
  have val {a b c : ℝ} (i : a ∈ band) (j : b ∈ band) (l : c ∈ band)
      (t : tracks R u m a b c) :
      Tendsto (fun v => measured g k m v a b c) u (𝓝 (box (relative P S) R a b c)) :=
    mesh_log hg w hS (cell_live (mul_pos (pos i) hR) (mul_pos (pos j) hR)
      (mul_pos (pos l) hR)) t
  have a := val b1 b1 b1 s.a
  have b := val b1 b1 b3 s.b
  have c := val b1 b3 b3 s.c
  have d := val b3 b3 b3 s.d
  have e := val b2 b2 b2 s.e
  have z := pressure_cancel P R (-(P (refPeriod S)/S^3))
  rw [← z.1,← z.2]
  exact ⟨((((a.add (b.const_mul 3)).add (c.const_mul 3)).add d).div_const 8).sub e,
    (((a.const_mul 3).sub b).div_const 2).rexp⟩

end YMCS.Five
end
