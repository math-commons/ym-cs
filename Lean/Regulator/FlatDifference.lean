import FlatCommutation
open Matrix Filter Finset
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Torus.WilsonFlat
noncomputable section
variable {N : Shape} {U : Field N} {ι : Type} [Fintype ι] [DecidableEq ι]

def dif (U : Field N) (i : Axis) := 1 - T U i
def lap (U : Field N) (i : Axis) := star (dif U i) * dif U i
def odd (U : Field N) (i : Axis) := T U i - star (T U i)
lemma pass {X : Space N} (i : Axis) (h : Commute (T U i) X) :
    Commute (star (T U i)) X := by
  obtain ⟨e,f⟩ := unit U i
  show _ * _ = _ * _
  calc
    _ = star (T U i) * X * (T U i * star (T U i)) := by rw [f,mul_one]
    _ = _ := by rw [← mul_assoc,mul_assoc _ X,← h.eq,← mul_assoc,e,one_mul]

lemma pass_odd {X : Space N} (i : Axis) (h : Commute (T U i) X) :
    Commute (odd U i) X := h.sub_left (pass i h)

lemma pass_lap {X : Space N} (i : Axis) (h : Commute (T U i) X) :
    Commute (lap U i) X := by
  rw [lap,dif,star_sub,star_one]
  exact ((Commute.one_left X).sub_left (pass i h)).mul_left ((Commute.one_left X).sub_left h)

lemma comm_lap (h : energy U = 0) (i j : Axis) : Commute (lap U i) (lap U j) :=
  pass_lap i (pass_lap j (commute h j i)).symm

lemma lap_eq (U : Field N) (i : Axis) :
    lap U i = 1 + 1 - (T U i + star (T U i)) := by
  rw [lap,dif,star_sub,star_one,sub_mul,mul_sub,mul_sub,(unit U i).1]
  noncomm_ring

lemma odd_square (U : Field N) (i : Axis) :
    lap U i * lap U i - odd U i * odd U i = (4 : ℕ) • lap U i := by
  rw [lap_eq,odd]
  generalize h : T U i = R
  have hT := unit U i
  rw [h] at hT
  calc
    _ = (4 : ℕ) • (1+1-(R+star R)) + ((2 : ℕ) • (R*star R + star R*R - (1+1))) := by
      noncomm_ring
    _ = _ := by rw [hT.1,hT.2,sub_self,smul_zero,add_zero]

def even (U : Field N) := (∑ i, lap U i) - (1 + 1)

lemma lap_cross (h : energy U = 0) (i j : Axis) :
    lap U i * lap U j = star (dif U i * dif U j) * (dif U i * dif U j) := by
  have h : Commute (lap U i) (star (dif U j)) := by
    rw [dif,star_sub,star_one]
    exact (Commute.one_right _).sub_right (pass j (pass_lap i (commute h i j)).symm).symm
  rw [star_mul,← mul_assoc,mul_assoc (star (dif U j))]
  change _ = star (dif U j) * lap U i * dif U j
  rw [← h.eq,mul_assoc]
  rfl

lemma even_square (h : energy U = 0) :
    even U * even U =
    (4 : ℕ) • (1 : Space N) +
    (2 : ℕ) • (lap U 0 * lap U 1 + lap U 0 * lap U 2 + lap U 1 * lap U 2) +
    ((lap U 0 * lap U 0 - (4 : ℕ) • lap U 0) + (lap U 1 * lap U 1 - (4 : ℕ) • lap U 1) +
      (lap U 2 * lap U 2 - (4 : ℕ) • lap U 2)) := by
  simp only [even,Fin.sum_univ_three,sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one]
  rw [(comm_lap h 1 0).eq,(comm_lap h 2 0).eq,(comm_lap h 2 1).eq]
  abel

end
end YMCS.Torus.WilsonFlat
