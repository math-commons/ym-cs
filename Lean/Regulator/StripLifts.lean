import StripProjection
import UncutReference
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

namespace Coupling

abbrev Cube (n : ℕ) := Axis → Fin (2*n+1)
def place (x : Site M) (v : Cube n) : Site M := fun i => x i + (v i).val - n
def insertAt (x : Site M) (e : Cube n × Axis) : Site M × Axis := (place x e.1,e.2)

lemma embed (x : Site M) (h : Tall (2*n+1) M) :
    Function.Injective (insertAt (n := n) x) := by
  rintro ⟨v,i⟩ ⟨w,j⟩ a
  have t : place x v = place x w := congrArg Prod.fst a
  have b : i = j := congrArg Prod.snd a
  have e : v = w := by
    funext k
    have p := congrFun t k
    simp only [place,sub_left_inj,add_right_inj] at p
    have u := congrArg ZMod.val p
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (v k).isLt (h k)),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le (w k).isLt (h k))] at u
    exact Fin.ext u
  rw [e,b]

lemma lift_word (p : List Dir) (h : p.length ≤ n) :
    ∃ v : Cube n, ∀ {M : Shape} (U : Field M) (x : Site M),
      (links U).endAt x p = place x v := by
  induction p generalizing n with
  | nil =>
    refine ⟨fun _ => ⟨n,by omega⟩,?_⟩
    intro M U x
    funext i
    simp [place,Links.endAt]
  | cons a p ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      obtain ⟨v,t⟩ := ih (n := n) (by simpa using h)
      rcases a with ⟨j,b⟩
      let c (i : Axis) : ℕ := if i = j then (if b then 0 else 2) else 1
      have hc (i) : (v i).val + c i < 2*(n+1)+1 := by
        have : c i ≤ 2 := by unfold c; split_ifs <;> decide
        have := (v i).isLt
        omega
      refine ⟨fun i => ⟨_,hc i⟩,?_⟩
      intro M U x
      rw [Links.start,t]
      funext i
      by_cases e : i = j
      · subst j
        cases b <;> simp [place,links,c] <;> ring
      · cases b <;> simp [place,links,c,e] <;> ring

/-- Dependence only on equal *lifted* links, including across shapes. -/
def Match (x : Site M) (y : Site N) (n : ℕ) (U : Field M) (V : Field N) :=
  ∀ p : List Dir, p.length ≤ n → ∀ i, U ((links U).endAt x p,i) = V ((links V).endAt y p,i)

lemma agree {x : Site M} {y : Site N} {U : Field M} {V : Field N}
    (h : U ∘ insertAt (n := n) x = V ∘ insertAt (n := n) y) :
    Match x y n U V := by
  intro p hp i
  obtain ⟨v,e⟩ := lift_word p hp
  rw [e,e]
  exact congrFun h (v,i)

end Coupling

end
end YMCS.Torus.Vacuum.Forest
