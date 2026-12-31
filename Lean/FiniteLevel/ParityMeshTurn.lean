import ParityMeshIntegral
/-!
# Permuting the antiperiodic modes to midpoint order
-/
set_option autoImplicit false
noncomputable section
open Finset Real MeasureTheory Filter
open scoped Classical ComplexConjugate Topology
namespace YMCS.Curvature.Block.Wilson.Quadrature
open YMCS.Terminal.Band hiding volume
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Torus
open Bloch
variable {L : ℕ+}
open YMCS.Marked.FiniteLevel.FiveBox YMCS.Marked.FiniteLevel.MixedUV.Axial
open scoped Fin.NatCast

def rotate (L : ℕ+) (t : ℕ) : Equiv.Perm (Grid L) :=
  let e := Equiv.addRight (t:Fin L.val)
  e.prodCongr (e.prodCongr e)

lemma half_period {t : ℕ} (h : L.val = 2*t) :
    Fourier.phase L t = -1 := by
  have p : t ≠ 0 := by intro e; simp [e] at h
  have v : (t:ℂ) ≠ 0 := by exact_mod_cast p
  rw [Fourier.phase,Momentum.angle,h,← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  field_simp

lemma change_half {t : ℕ} (h : L.val = 2*t) (j : Fin L.val) :
    Fourier.phase L (j + (t:Fin L.val)).val = -Fourier.phase L j := by
  have e : (j + (t:Fin L.val)).val = (j.val+t)%L.val := by
    change (j.val+t%L.val)%L.val = _
    rw [Nat.add_mod_mod]
  rw [e,Differences.phase_mod,Fourier.phase,Nat.cast_add,Momentum.add]
  change Fourier.phase L j * Fourier.phase L t = _
  rw [half_period h,mul_neg_one]

lemma centered_mode {t : ℕ} (h : L.val = 2*t) (k : Grid L) (a : Axis) :
    cis (q (rotate L t k) a) = cis (center k a) := by
  have v : Fourier.phase L (pitchOf (rotate L t k) a) =
      -Fourier.phase L (pitchOf k a) := by
    fin_cases a
    · exact change_half h k.1
    · exact change_half h k.2.1
    · exact change_half h k.2.2
  have w : cis (-π) = -1 := by
    rw [cis,Complex.ofReal_neg,neg_mul,Complex.exp_neg_pi_mul_I]
  rw [center,sub_eq_add_neg,cis_add,w,cis_q,cis_q,v,mul_neg,mul_neg_one]

lemma radial_rotate {t : ℕ} (h : L.val = 2*t) (k : Grid L) :
    radial (q (rotate L t k)) = radial (center k) := by
  have b (a : Axis) := congrArg Complex.re (centered_mode h k a)
  have c (a : Axis) := congrArg Complex.im (centered_mode h k a)
  simp only [Differences.Sample.real_part,Differences.Sample.imag_part] at b c
  have s : sine (q (rotate L t k)) = sine (center k) := funext c
  have v : cosine (q (rotate L t k)) = cosine (center k) := funext b
  simp only [radial,even,s,v,b]

def localSlope (p : Triple) := -4 * radial p

theorem actual_midpoint (h : Even L.val) : Differences.meanSlope L = midpoint localSlope L := by
  obtain ⟨t,g⟩ := h
  rw [← two_mul] at g
  rw [Differences.meanSlope,midpoint,← Equiv.sum_comp (rotate L t)
    (fun p => Bloch.scalar (q p) (q p))]
  simp only [scalar_self,radial_rotate g,localSlope]

#print axioms centered_mode
#print axioms radial_rotate
#print axioms actual_midpoint
end YMCS.Curvature.Block.Wilson.Quadrature
end
