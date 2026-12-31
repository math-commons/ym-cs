import ContinuumSignature
/-!
# Parity signature stated directly for the continuum correlation

The two fields are ordered 00 then 01. All three levels use the same cube,
reference volume, labels and time fractions. Time is coordinate 2.
-/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology
namespace YMCS.Torus.ParityClover
open Grid
variable {L g t : ℝ}

lemma imaginary_form (hg : 0 < g) (h : Geometry L t) (k : ℤ) :
    mixed hg h k = ((mixed hg h k).im:ℂ)*Complex.I := by
  have r := congrArg Complex.re (imaginary hg h k)
  simp only [Complex.star_def,Complex.conj_re,Complex.neg_re] at r
  apply Complex.ext
  · simp
    linarith
  simp

/-- The complex coefficient for the original, ordered, normalized correlation.
The inner limit is the separated continuum field in FixedTorusFields. -/
theorem physical_signature (hg : 0 < g) :
    ∃ l : ℕ+, Odd l.val ∧ 32 ≤ l.val ∧
      ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L, ∀ᶠ v : ℕ+ in atTop,
        Tendsto (fun u : ℕ => L / (8*v.val*(l.val:ℝ)^u)) atTop (𝓝 0) ∧
        ∀ k : ℤ, -1 ≤ k → k ≤ 1 →
          Tendsto (fun u : ℕ =>
            let t := 1 / (16*v.val*(l.val:ℝ)^u)
            let d := L / (8*v.val*(l.val:ℝ)^u)
            (d^5 : ℝ) • Continuum.correlation hg k hL (labels diagonal shear) (sites L t))
          atTop (𝓝 (((-(3*(k:ℝ)*g)/(32*Real.pi^3):ℝ):ℂ) * Complex.I)) := by
  obtain ⟨l,odd,size,h⟩ := fixed_cube_coefficient hg
  refine ⟨l,odd,size,?_⟩
  filter_upwards [h] with L f hL
  filter_upwards [f hL] with v a
  have e (u : ℕ) : fraction (separationIndex v l u) = 1 / (16*v.val*(l.val:ℝ)^u) := by
    simp [fraction,separationIndex,mul_assoc]
  constructor
  · refine ((sep_limit L).comp (short_separation (by omega : 2 ≤ l.val) v)).congr ?_
    intro u
    rw [Function.comp_apply,distance,e]
    ring
  intro k hk jk
  have c := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (a.2.2 k hk jk)).mul_const Complex.I
  refine c.congr ?_
  intro u
  dsimp only
  rw [Function.comp_apply,scaledPair_eq,← e,Complex.ofReal_mul,Complex.real_smul]
  change _ = _ * mixed hg (geom (separationIndex v l u) hL) k
  rw [mul_assoc,← imaginary_form]

#print axioms physical_signature
end YMCS.Torus.ParityClover
end
