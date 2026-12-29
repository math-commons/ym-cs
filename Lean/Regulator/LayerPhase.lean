import SiteCut
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Layers
noncomputable section
variable {N : Shape}
variable {S H L E A B C : Kernel N}

variable {P : Kernel N} {m : ℕ}

open Cells
variable {l : ℕ+} {M : Shape} {i j : Axis}

variable {φ : Site N → ZMod l.val} {d : ZMod l.val}

def phase (l : ℕ+) (M : Shape) (i : Axis) (x : Site (fine l M)) : ZMod l.val :=
  ZMod.castHom (show l.val ∣ (fine l M i).val from dvd_mul_right _ _) (ZMod l.val) (x i)

lemma phase_step (x : Site (fine l M)) (i : Axis) :
    phase l M i (step x i) = phase l M i x + 1 := by
  simp only [phase,step,Pi.add_apply,Pi.single_eq_same,map_add,map_one]

lemma phase_side (x : Site (fine l M)) (h : i ≠ j) :
    phase l M i (step x j) = phase l M i x := by
  simp [phase,step,h]

def keep (φ : Site N → ZMod l.val) := screen (fun x => φ x = 0)

def Advances (φ : Site N → ZMod l.val) (d : ZMod l.val) (A : Kernel N) :=
  ∀ a b, A a b ≠ 0 → φ b.1 = φ a.1 + d

lemma walk_mul {a b : State N} (h : (A*B) a b ≠ 0) :
    ∃ c, A a c ≠ 0 ∧ B c b ≠ 0 := by
  by_contra! e
  apply h
  rw [mul_apply]
  exact sum_eq_zero fun c _ => by
    by_cases w : A a c = 0
    · rw [w,zero_mul]
    · rw [e c w,mul_zero]

lemma Advances.back (p : Advances φ d A) : Advances φ (-d) (star A) := by
  intro a b h
  have c : A b a ≠ 0 := fun z => h (by rw [star_eq_conjTranspose,conjTranspose_apply,z,star_zero])
  rw [p b a c,add_neg_cancel_right]

lemma Advances.power (p : Advances φ d A) (m : ℕ) : Advances φ (m*d) (A^m) := by
  induction m with
  | zero =>
    intro a b h
    rw [pow_zero] at h
    have e : a = b := by by_contra ne; exact h (one_apply_ne ne)
    simp [e]
  | succ m ih =>
    intro a b h
    rw [pow_succ] at h
    obtain ⟨c,x,y⟩ := walk_mul h
    rw [p c b y,ih a c x,Nat.cast_succ,add_mul,one_mul,add_assoc]
end
end YMCS.Torus.WilsonFree.Layers
