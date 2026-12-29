import TimeKernel

/-!
# A uniform reflection estimate controls every physical difference order
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Marked.Stress.Time
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
open Torus.Bridge.Chart Real
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {t x y z u v a b : ℝ} {n m j r : ℕ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}
variable {A C : ι → ℝ} {N M J K : ι → ℕ} {Q : ι → Mesh 1}
variable {F G X : ℕ → ℝ} {B D Y : ι → ℕ → ℝ}
variable {I : Type} [Fintype I] {W : ℕ → ℂ} {c : I → ℝ} {s : I → ℕ}

def Reflected (F G : ℕ → ℝ) (n : ℕ) (b : ℝ) :=
  ∀ (I : Type) (_ : Fintype I) (c : I → ℝ) (s : I → ℕ),
    (∑ i, c i * G (s i))^2 ≤ b * kernel F n c s

lemma Reflected.control (h : Reflected F G n b) (v : Units F X) (q : b ≤ z^2) (u : 0 ≤ z)
    (p : 0 < a) (r : ℕ) (i : 2 ≤ m) :
    |step a G r m| ≤ z * step a F r m := by
  obtain ⟨I,o,c,s,k⟩ := scheme a r
  obtain ⟨g,e⟩ := v.control k p i n
  have t : 0 ≤ kernel F n c (fun u => m+s u) :=
    le_trans (mul_nonneg (pow_nonneg (v.nn 0) _) (sq_nonneg _))
      (le_hasSum (v.double i n c s) 0 (fun j _ => mul_nonneg (pow_nonneg (v.nn j) _) (sq_nonneg _)))
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg u g)).mp
  rw [sq_abs,k G m,mul_pow]
  exact (h I o c (fun u => m+s u)).trans (mul_le_mul q e t (sq_nonneg _))

lemma Units.positive (e : Units F X) : Positive F :=
  ⟨X,fun _ => 1,e.nn,e.le,fun _ => zero_le_one,fun m i => by simpa using e.read m i⟩

theorem reflected_all [l.NeBot] (a : Fine A l) (w : movingLimit A l B f)
    (v : movingLimit A l D g) (d : Smooth f) (z : ℝ) (u : 0 ≤ z)
    (e : ∀ᶠ i in l, ∃ X n b, Units (B i) X ∧ Reflected (B i) (D i) n b ∧ b ≤ z^2) :
    All A l D g := by
  apply dominated (x:=z) a w v d
  intro r
  filter_upwards [e] with i h m y
  obtain ⟨_,_,_,s,t,p⟩ := h
  rw [diffs_step,diffs_step]
  exact t.control s p u (a.1 i) r y

#print axioms Reflected.control
#print axioms Units.positive
#print axioms reflected_all

end YMCS.Marked.Stress.Time
