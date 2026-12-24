import Jump
import QuadraticIdentity
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem AdynatosStep0 : ∀ a b : ℤ, ((1)*a*a*a + (-1)*a + (-1)*b*b*b*b + (-2)*b + (2) : ℤ) = 0 → False := by
  intro a b eq
  have iden : (((((((1)*a)*a)+((-2)*a))+(((-2)*a)*b))+(3))+(((4)*b)*b)) * (((((((((((((32)*b)*b)+(8))+((-8)*b))+(((((18)*b)*b)*b)*b))+(((8)*a)*b))+((((((2)*b)*b)*b)*b)*b))+((((8)*a)*b)*b))+((4)*a))+(((((8)*a)*b)*b)*b))+((((((1)*a)*b)*b)*b)*b))+((((8)*a)*a)*b)) = (((((12)*b)+(((-2)*b)*b))+((((8)*b)*b)*b))+(((((1)*b)*b)*b)*b)) ^ 2 + (1) * (((-4)+(((2)*b)*b))+((((2)*b)*b)*b)) ^ 2 := by
    linear_combination ((4) + (-8)*b + (-8)*b*b + (8)*b*b*b + (1)*b*b*b*b + (8)*a*b) * eq
  have bez : (1216 : ℤ) = (((18)+((18)*b))+(((28)*b)*b)) * (((((12)*b)+(((-2)*b)*b))+((((8)*b)*b)*b))+(((((1)*b)*b)*b)*b)) + ((((-304)+((54)*b))+(((-107)*b)*b))+((((-14)*b)*b)*b)) * (((-4)+(((2)*b)*b))+((((2)*b)*b)*b)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(1)) p = -1 → (p : ℤ) ∣ (((((((1)*a)*a)+((-2)*a))+(((-2)*a)*b))+(3))+(((4)*b)*b)) →
      (p : ℤ) ∣ (((((((((((((32)*b)*b)+(8))+((-8)*b))+(((((18)*b)*b)*b)*b))+(((8)*a)*b))+((((((2)*b)*b)*b)*b)*b))+((((8)*a)*b)*b))+((4)*a))+(((((8)*a)*b)*b)*b))+((((((1)*a)*b)*b)*b)*b))+((((8)*a)*a)*b)) → (p : ℤ) ∣ (((((12)*b)+(((-2)*b)*b))+((((8)*b)*b)*b))+(((((1)*b)*b)*b)*b)) → (p : ℤ) ∣ (((-4)+(((2)*b)*b))+((((2)*b)*b)*b)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 1216 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 19] 6 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · norm_num at hJ
    · exact Adynatos.QuadraticIdentity.exclude 19 (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (-1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-2)) (.var 0))) (.lit (2))) [(.add (.add (.add (.mul (.lit (12)) (.var 0)) (.mul (.mul (.lit (-2)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (8)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))), (.add (.add (.lit (-4)) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0)))] [(.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (-2)) (.var 1))) (.mul (.mul (.lit (-2)) (.var 1)) (.var 0))) (.lit (3))) (.mul (.mul (.lit (4)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.lit (32)) (.var 0)) (.var 0)) (.lit (8))) (.mul (.lit (-8)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (18)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.lit (8)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (8)) (.var 1)) (.var 0)) (.var 0))) (.mul (.lit (4)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (8)) (.var 1)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (8)) (.var 1)) (.var 1)) (.var 0)))] b a
        (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
  have mem2 : (((((((1)*a)*a)+((-2)*a))+(((-2)*a)*b))+(3))+(((4)*b)*b)) % 4 ∈ [3] := Adynatos.QuadraticIdentity.restrict 4
    (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (-1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-2)) (.var 0))) (.lit (2))) (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (-2)) (.var 1))) (.mul (.mul (.lit (-2)) (.var 1)) (.var 0))) (.lit (3))) (.mul (.mul (.lit (4)) (.var 0)) (.var 0))) [3] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem2
  have nonneg : 0 ≤ (((((((1)*a)*a)+((-2)*a))+(((-2)*a)*b))+(3))+(((4)*b)*b)) := by nlinarith [sq_nonneg (2*1*a + ((-2) + (-2)*b)), sq_nonneg (2*12*b + (-8))]
  have pos : 0 < (((((((1)*a)*a)+((-2)*a))+(((-2)*a)*b))+(3))+(((4)*b)*b)) := Adynatos.QuadraticIdentity.left_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) nonneg
  have grp2 : (((((((1)*a)*a)+((-2)*a))+(((-2)*a)*b))+(3))+(((4)*b)*b)) % 4 = 3 := by omega
  obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
    (Adynatos.QuadraticIdentity.symbols 4 [3] (by decide) (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
  exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2] 8 (by norm_num) (by norm_num)
    (by norm_num)) hU hV
theorem AdynatosStep1 : ∀ a b : ℤ, ((1)*a*a*a + (1)*a + (-1)*b*b*b*b + (-1)*b + (-4) : ℤ) = 0 → False := by
  intro a b eq
  have iden : (((((((1)*a)*a)+((1)*a))+(5))+((4)*b))+(((2)*b)*b)) * ((((((((((((52)+((124)*b))+(((128)*b)*b))+((((64)*b)*b)*b))+(((((12)*b)*b)*b)*b))+((-4)*a))+(((-12)*a)*b))+((((-8)*a)*b)*b))+((((((4)*a)*b)*b)*b)*b))+(((-12)*a)*a))+((((-16)*a)*a)*b))+(((((-8)*a)*a)*b)*b)) = ((((7)+((5)*b))+(((-1)*b)*b))+(((((2)*b)*b)*b)*b)) ^ 2 + (3) * ((((7)+((15)*b))+(((11)*b)*b))+((((2)*b)*b)*b)) ^ 2 := by
    linear_combination ((-16) + (-28)*b + (-16)*b*b + (4)*b*b*b*b + (-12)*a + (-16)*a*b + (-8)*a*b*b) * eq
  have bez : (1190 : ℤ) = (((-445)+((-1304)*b))+(((-316)*b)*b)) * ((((7)+((5)*b))+(((-1)*b)*b))+(((((2)*b)*b)*b)*b)) + ((((615)+((304)*b))+(((-434)*b)*b))+((((316)*b)*b)*b)) * ((((7)+((15)*b))+(((11)*b)*b))+((((2)*b)*b)*b)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(3)) p = -1 → (p : ℤ) ∣ (((((((1)*a)*a)+((1)*a))+(5))+((4)*b))+(((2)*b)*b)) →
      (p : ℤ) ∣ ((((((((((((52)+((124)*b))+(((128)*b)*b))+((((64)*b)*b)*b))+(((((12)*b)*b)*b)*b))+((-4)*a))+(((-12)*a)*b))+((((-8)*a)*b)*b))+((((((4)*a)*b)*b)*b)*b))+(((-12)*a)*a))+((((-16)*a)*a)*b))+(((((-8)*a)*a)*b)*b)) → (p : ℤ) ∣ ((((7)+((5)*b))+(((-1)*b)*b))+(((((2)*b)*b)*b)*b)) → (p : ℤ) ∣ ((((7)+((15)*b))+(((11)*b)*b))+((((2)*b)*b)*b)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 1190 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 5, 7, 17] 1 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · norm_num at hJ
    · exact Adynatos.QuadraticIdentity.exclude 5 (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-4))) [(.add (.add (.add (.lit (7)) (.mul (.lit (5)) (.var 0))) (.mul (.mul (.lit (-1)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0)) (.var 0))), (.add (.add (.add (.lit (7)) (.mul (.lit (15)) (.var 0))) (.mul (.mul (.lit (11)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0)))] [(.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (1)) (.var 1))) (.lit (5))) (.mul (.lit (4)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.lit (52)) (.mul (.lit (124)) (.var 0))) (.mul (.mul (.lit (128)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (64)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (12)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-4)) (.var 1))) (.mul (.mul (.lit (-12)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.lit (-8)) (.var 1)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.mul (.lit (4)) (.var 1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.lit (-12)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.lit (-16)) (.var 1)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-8)) (.var 1)) (.var 1)) (.var 0)) (.var 0)))] b a
        (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
    · norm_num at hJ
    · exact Adynatos.QuadraticIdentity.exclude 17 (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-4))) [(.add (.add (.add (.lit (7)) (.mul (.lit (5)) (.var 0))) (.mul (.mul (.lit (-1)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0)) (.var 0))), (.add (.add (.add (.lit (7)) (.mul (.lit (15)) (.var 0))) (.mul (.mul (.lit (11)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0)))] [(.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (1)) (.var 1))) (.lit (5))) (.mul (.lit (4)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.lit (52)) (.mul (.lit (124)) (.var 0))) (.mul (.mul (.lit (128)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (64)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (12)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-4)) (.var 1))) (.mul (.mul (.lit (-12)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.lit (-8)) (.var 1)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.mul (.lit (4)) (.var 1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.lit (-12)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.lit (-16)) (.var 1)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-8)) (.var 1)) (.var 1)) (.var 0)) (.var 0)))] b a
        (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
  have mem2 : (((((((1)*a)*a)+((1)*a))+(5))+((4)*b))+(((2)*b)*b)) % 4 ∈ [1, 3] := Adynatos.QuadraticIdentity.restrict 4
    (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-4))) (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (1)) (.var 1))) (.lit (5))) (.mul (.lit (4)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))) [1, 3] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem2
  have mem3 : (((((((1)*a)*a)+((1)*a))+(5))+((4)*b))+(((2)*b)*b)) % 9 ∈ [2, 5, 6, 8] := Adynatos.QuadraticIdentity.restrict 9
    (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-4))) (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (1)) (.var 1))) (.lit (5))) (.mul (.lit (4)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))) [2, 5, 6, 8] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem3
  have nonneg : 0 ≤ (((((((1)*a)*a)+((1)*a))+(5))+((4)*b))+(((2)*b)*b)) := by nlinarith [sq_nonneg (2*1*a + ((1))), sq_nonneg (2*8*b + (16))]
  have pos : 0 < (((((((1)*a)*a)+((1)*a))+(5))+((4)*b))+(((2)*b)*b)) := Adynatos.QuadraticIdentity.left_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) nonneg
  have grp2 : (((((((1)*a)*a)+((1)*a))+(5))+((4)*b))+(((2)*b)*b)) % 4 = 1 ∨ (((((((1)*a)*a)+((1)*a))+(5))+((4)*b))+(((2)*b)*b)) % 4 = 3 := by omega
  have grp3 : (((((((1)*a)*a)+((1)*a))+(5))+((4)*b))+(((2)*b)*b)) % 3 = 2 ∨ (((((((1)*a)*a)+((1)*a))+(5))+((4)*b))+(((2)*b)*b)) % 9 = 6 := by omega
  rcases grp2 with g2 | g2
  · rcases grp3 with g3 | g3
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 12 [5] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 3 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 12 [11] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
  · rcases grp3 with g3 | g3
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 12 [11] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 3 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 12 [5] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
theorem AdynatosStep2 : ∀ a b : ℤ, ((1)*a*a*a + (1)*a*b + (-1)*b*b*b*b + (-4) : ℤ) = 0 → False := by
  intro a b eq
  have iden : (((((((1)*a)*a)+((1)*a))+(2))+((-1)*b))+(((1)*b)*b)) * (((((((((((-28)*b)+(((32)*b)*b))+((((-16)*b)*b)*b))+((8)*a))+(((4)*a)*b))+((((-4)*a)*b)*b))+((((((4)*a)*b)*b)*b)*b))+(((-4)*a)*a))+((((8)*a)*a)*b))+(((((-4)*a)*a)*b)*b)) = ((((-2)+((8)*b))+(((-5)*b)*b))+(((((2)*b)*b)*b)*b)) ^ 2 + (3) * ((((2)+((2)*b))+(((-3)*b)*b))+((((2)*b)*b)*b)) ^ 2 := by
    linear_combination ((4) + (12)*b + (-8)*b*b + (4)*b*b*b*b + (-4)*a + (8)*a*b + (-4)*a*b*b) * eq
  have bez : (228 : ℤ) = (((-46)+((-11)*b))+(((34)*b)*b)) * ((((-2)+((8)*b))+(((-5)*b)*b))+(((((2)*b)*b)*b)*b)) + ((((68)+((105)*b))+(((-40)*b)*b))+((((-34)*b)*b)*b)) * ((((2)+((2)*b))+(((-3)*b)*b))+((((2)*b)*b)*b)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(3)) p = -1 → (p : ℤ) ∣ (((((((1)*a)*a)+((1)*a))+(2))+((-1)*b))+(((1)*b)*b)) →
      (p : ℤ) ∣ (((((((((((-28)*b)+(((32)*b)*b))+((((-16)*b)*b)*b))+((8)*a))+(((4)*a)*b))+((((-4)*a)*b)*b))+((((((4)*a)*b)*b)*b)*b))+(((-4)*a)*a))+((((8)*a)*a)*b))+(((((-4)*a)*a)*b)*b)) → (p : ℤ) ∣ ((((-2)+((8)*b))+(((-5)*b)*b))+(((((2)*b)*b)*b)*b)) → (p : ℤ) ∣ ((((2)+((2)*b))+(((-3)*b)*b))+((((2)*b)*b)*b)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 228 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 3, 19] 2 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · norm_num at hJ
    · norm_num at hJ
    · norm_num at hJ
  have mem2 : (((((((1)*a)*a)+((1)*a))+(2))+((-1)*b))+(((1)*b)*b)) % 8 ∈ [2, 6] := Adynatos.QuadraticIdentity.restrict 8
    (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.lit (-4))) (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (1)) (.var 1))) (.lit (2))) (.mul (.lit (-1)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) [2, 6] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem2
  have mem3 : (((((((1)*a)*a)+((1)*a))+(2))+((-1)*b))+(((1)*b)*b)) % 3 ∈ [1] := Adynatos.QuadraticIdentity.restrict 3
    (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.lit (-4))) (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (1)) (.var 1))) (.lit (2))) (.mul (.lit (-1)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) [1] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem3
  have nonneg : 0 ≤ (((((((1)*a)*a)+((1)*a))+(2))+((-1)*b))+(((1)*b)*b)) := by nlinarith [sq_nonneg (2*1*a + ((1))), sq_nonneg (2*4*b + (-4))]
  have pos : 0 < (((((((1)*a)*a)+((1)*a))+(2))+((-1)*b))+(((1)*b)*b)) := Adynatos.QuadraticIdentity.left_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) nonneg
  have grp2 : (((((((1)*a)*a)+((1)*a))+(2))+((-1)*b))+(((1)*b)*b)) % 8 = 2 ∨ (((((((1)*a)*a)+((1)*a))+(2))+((-1)*b))+(((1)*b)*b)) % 8 = 6 := by omega
  have grp3 : (((((((1)*a)*a)+((1)*a))+(2))+((-1)*b))+(((1)*b)*b)) % 3 = 1 := by omega
  rcases grp2 with g2 | g2
  · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 2 (by omega) iden
      (Adynatos.QuadraticIdentity.symbols 12 [5] (by decide) (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
  · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 2 (by omega) iden
      (Adynatos.QuadraticIdentity.symbols 12 [11] (by decide) (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
theorem AdynatosStep3 : ∀ a b : ℤ, ((1)*a*a*a + (1)*a*b + (-1)*b*b*b*b + (1)*b + (3) : ℤ) = 0 → False := by
  intro a b eq
  have iden : (((((2)*a)+(1))+((4)*b))+(((1)*b)*b)) * (((((((((1)+((12)*b))+(((18)*b)*b))+((((8)*b)*b)*b))+(((((1)*b)*b)*b)*b))+((-2)*a))+(((-8)*a)*b))+((((-2)*a)*b)*b))+(((4)*a)*a)) = ((((22)+((25)*b))+(((6)*b)*b))+((((1)*b)*b)*b)) ^ 2 + (-3) * (((-13)+((-14)*b))+(((-3)*b)*b)) ^ 2 := by
    linear_combination ((8)) * eq
  have bez : (996 : ℤ) = ((-691)+((-195)*b)) * ((((22)+((25)*b))+(((6)*b)*b))+((((1)*b)*b)*b)) + (((-1246)+((-317)*b))+(((-65)*b)*b)) * (((-13)+((-14)*b))+(((-3)*b)*b)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(-3)) p = -1 → (p : ℤ) ∣ (((((2)*a)+(1))+((4)*b))+(((1)*b)*b)) →
      (p : ℤ) ∣ (((((((((1)+((12)*b))+(((18)*b)*b))+((((8)*b)*b)*b))+(((((1)*b)*b)*b)*b))+((-2)*a))+(((-8)*a)*b))+((((-2)*a)*b)*b))+(((4)*a)*a)) → (p : ℤ) ∣ ((((22)+((25)*b))+(((6)*b)*b))+((((1)*b)*b)*b)) → (p : ℤ) ∣ (((-13)+((-14)*b))+(((-3)*b)*b)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 996 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 3, 83] 2 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · norm_num at hJ
    · norm_num at hJ
    · norm_num at hJ
  have mem2 : (((((2)*a)+(1))+((4)*b))+(((1)*b)*b)) % 4 ∈ [3] := Adynatos.QuadraticIdentity.restrict 4
    (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (1)) (.var 0))) (.lit (3))) (.add (.add (.add (.mul (.lit (2)) (.var 1)) (.lit (1))) (.mul (.lit (4)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) [3] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem2
  have mem3 : (((((2)*a)+(1))+((4)*b))+(((1)*b)*b)) % 81 ∈ [1, 4, 7, 9, 10, 13, 16, 19, 22, 25, 28, 31, 34, 36, 37, 40, 43, 46, 49, 52, 54, 55, 58, 61, 63, 64, 67, 70, 73, 76, 79] := Adynatos.QuadraticIdentity.restrict 81
    (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (1)) (.var 0))) (.lit (3))) (.add (.add (.add (.mul (.lit (2)) (.var 1)) (.lit (1))) (.mul (.lit (4)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) [1, 4, 7, 9, 10, 13, 16, 19, 22, 25, 28, 31, 34, 36, 37, 40, 43, 46, 49, 52, 54, 55, 58, 61, 63, 64, 67, 70, 73, 76, 79] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem3
  have grp2 : (((((2)*a)+(1))+((4)*b))+(((1)*b)*b)) % 4 = 3 := by omega
  have grp3 : (((((2)*a)+(1))+((4)*b))+(((1)*b)*b)) % 3 = 1 ∨ (((((2)*a)+(1))+((4)*b))+(((1)*b)*b)) % 27 = 9 ∨ (((((2)*a)+(1))+((4)*b))+(((1)*b)*b)) % 81 = 54 := by omega
  rcases grp3 with g3 | g3 | g3
  · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
      (Adynatos.QuadraticIdentity.symbols 12 [5, 7] (by decide) (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
  · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 9 (by omega) iden
      (Adynatos.QuadraticIdentity.symbols 12 [5, 7] (by decide) (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
  · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 27 (by omega) iden
      (Adynatos.QuadraticIdentity.symbols 12 [5, 7] (by decide) (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
theorem AdynatosStep4 : ∀ a b : ℤ, ((1)*a*a*a + (1)*a*b + (-1)*b*b*b*b + (-1)*b + (3) : ℤ) = 0 → False := by
  intro a b eq
  have iden : (((((((1)*a)*a)+(((2)*a)*b))+(4))+((-2)*b))+(((2)*b)*b)) * ((((((((((((((16)+((-18)*b))+(((23)*b)*b))+((((-8)*b)*b)*b))+(((((4)*b)*b)*b)*b))+((((((-2)*b)*b)*b)*b)*b))+(((-7)*a)*b))+((((4)*a)*b)*b))+(((((-4)*a)*b)*b)*b))+((-3)*a))+((((((1)*a)*b)*b)*b)*b))+(((-4)*a)*a))+((((3)*a)*a)*b))+(((((2)*a)*a)*b)*b)) = ((((-1)+((-5)*b))+((((-2)*b)*b)*b))+(((((1)*b)*b)*b)*b)) ^ 2 + (2) * ((((-6)+((3)*b))+(((-3)*b)*b))+((((3)*b)*b)*b)) ^ 2 := by
    linear_combination ((-3) + (-15)*b + (10)*b*b + (1)*b*b*b*b + (-4)*a + (3)*a*b + (2)*a*b*b) * eq
  have bez : (69 : ℤ) = (((-15)+((30)*b))+(((-18)*b)*b)) * ((((-1)+((-5)*b))+((((-2)*b)*b)*b))+(((((1)*b)*b)*b)*b)) + ((((-9)+((3)*b))+(((-16)*b)*b))+((((6)*b)*b)*b)) * ((((-6)+((3)*b))+(((-3)*b)*b))+((((3)*b)*b)*b)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(2)) p = -1 → (p : ℤ) ∣ (((((((1)*a)*a)+(((2)*a)*b))+(4))+((-2)*b))+(((2)*b)*b)) →
      (p : ℤ) ∣ ((((((((((((((16)+((-18)*b))+(((23)*b)*b))+((((-8)*b)*b)*b))+(((((4)*b)*b)*b)*b))+((((((-2)*b)*b)*b)*b)*b))+(((-7)*a)*b))+((((4)*a)*b)*b))+(((((-4)*a)*b)*b)*b))+((-3)*a))+((((((1)*a)*b)*b)*b)*b))+(((-4)*a)*a))+((((3)*a)*a)*b))+(((((2)*a)*a)*b)*b)) → (p : ℤ) ∣ ((((-1)+((-5)*b))+((((-2)*b)*b)*b))+(((((1)*b)*b)*b)*b)) → (p : ℤ) ∣ ((((-6)+((3)*b))+(((-3)*b)*b))+((((3)*b)*b)*b)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 69 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [3, 23] 1 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · norm_num at hJ
    · exact Adynatos.QuadraticIdentity.exclude 23 (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (3))) [(.add (.add (.add (.lit (-1)) (.mul (.lit (-5)) (.var 0))) (.mul (.mul (.mul (.lit (-2)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))), (.add (.add (.add (.lit (-6)) (.mul (.lit (3)) (.var 0))) (.mul (.mul (.lit (-3)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (3)) (.var 0)) (.var 0)) (.var 0)))] [(.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (2)) (.var 1)) (.var 0))) (.lit (4))) (.mul (.lit (-2)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.lit (16)) (.mul (.lit (-18)) (.var 0))) (.mul (.mul (.lit (23)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (-8)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (4)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.mul (.lit (-2)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.lit (-7)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.lit (4)) (.var 1)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-4)) (.var 1)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-3)) (.var 1))) (.mul (.mul (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.lit (-4)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.lit (3)) (.var 1)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (2)) (.var 1)) (.var 1)) (.var 0)) (.var 0)))] b a
        (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
  have mem2 : (((((((1)*a)*a)+(((2)*a)*b))+(4))+((-2)*b))+(((2)*b)*b)) % 8 ∈ [5] := Adynatos.QuadraticIdentity.restrict 8
    (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (3))) (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (2)) (.var 1)) (.var 0))) (.lit (4))) (.mul (.lit (-2)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))) [5] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem2
  have nonneg : 0 ≤ (((((((1)*a)*a)+(((2)*a)*b))+(4))+((-2)*b))+(((2)*b)*b)) := by nlinarith [sq_nonneg (2*1*a + ((2)*b)), sq_nonneg (2*4*b + (-8))]
  have pos : 0 < (((((((1)*a)*a)+(((2)*a)*b))+(4))+((-2)*b))+(((2)*b)*b)) := Adynatos.QuadraticIdentity.left_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) nonneg
  have grp2 : (((((((1)*a)*a)+(((2)*a)*b))+(4))+((-2)*b))+(((2)*b)*b)) % 8 = 5 := by omega
  obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
    (Adynatos.QuadraticIdentity.symbols 8 [5] (by decide) (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
  exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2] 8 (by norm_num) (by norm_num)
    (by norm_num)) hU hV
theorem AdynatosStep5 : ∀ a b : ℤ, ((1)*a*a*a + (1)*a*b + (1)*a + (-1)*b*b*b*b + (1)*b + (-1) : ℤ) = 0 → False := by
  intro a b eq
  have iden : (((((2)*a)*a)+(2))+(((1)*b)*b)) * ((((((((((32)*b)*b)+((((-32)*b)*b)*b))+(((((8)*b)*b)*b)*b))+((32)*a))+(((-32)*a)*b))+((((((32)*a)*b)*b)*b)*b))+((((32)*a)*a)*b))+(((((-16)*a)*a)*b)*b)) = ((((-8)+((8)*b))+(((-4)*b)*b))+(((((8)*b)*b)*b)*b)) ^ 2 + (2) * ((((-12)*b)*b)+((((6)*b)*b)*b)) ^ 2 := by
    linear_combination ((64) + (-64)*b + (64)*b*b*b*b + (64)*a*b + (-32)*a*b*b) * eq
  have bez : (720 : ℤ) = (((-90)+((-90)*b))+(((69)*b)*b)) * ((((-8)+((8)*b))+(((-4)*b)*b))+(((((8)*b)*b)*b)*b)) + ((((-76)+((38)*b))+(((-64)*b)*b))+((((-92)*b)*b)*b)) * ((((-12)*b)*b)+((((6)*b)*b)*b)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(2)) p = -1 → (p : ℤ) ∣ (((((2)*a)*a)+(2))+(((1)*b)*b)) →
      (p : ℤ) ∣ ((((((((((32)*b)*b)+((((-32)*b)*b)*b))+(((((8)*b)*b)*b)*b))+((32)*a))+(((-32)*a)*b))+((((((32)*a)*b)*b)*b)*b))+((((32)*a)*a)*b))+(((((-16)*a)*a)*b)*b)) → (p : ℤ) ∣ ((((-8)+((8)*b))+(((-4)*b)*b))+(((((8)*b)*b)*b)*b)) → (p : ℤ) ∣ ((((-12)*b)*b)+((((6)*b)*b)*b)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 720 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 3, 5] 4 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · norm_num at hJ
    · norm_num at hJ
    · exact Adynatos.QuadraticIdentity.exclude 5 (.add (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (1)) (.var 0))) (.lit (-1))) [(.add (.add (.add (.lit (-8)) (.mul (.lit (8)) (.var 0))) (.mul (.mul (.lit (-4)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (8)) (.var 0)) (.var 0)) (.var 0)) (.var 0))), (.add (.mul (.mul (.lit (-12)) (.var 0)) (.var 0)) (.mul (.mul (.mul (.lit (6)) (.var 0)) (.var 0)) (.var 0)))] [(.add (.add (.mul (.mul (.lit (2)) (.var 1)) (.var 1)) (.lit (2))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.lit (32)) (.var 0)) (.var 0)) (.mul (.mul (.mul (.lit (-32)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (8)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (32)) (.var 1))) (.mul (.mul (.lit (-32)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.mul (.lit (32)) (.var 1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (32)) (.var 1)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-16)) (.var 1)) (.var 1)) (.var 0)) (.var 0)))] b a
        (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
  have mem2 : (((((2)*a)*a)+(2))+(((1)*b)*b)) % 8 ∈ [5] := Adynatos.QuadraticIdentity.restrict 8
    (.add (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (1)) (.var 0))) (.lit (-1))) (.add (.add (.mul (.mul (.lit (2)) (.var 1)) (.var 1)) (.lit (2))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) [5] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem2
  have nonneg : 0 ≤ (((((2)*a)*a)+(2))+(((1)*b)*b)) := by nlinarith [sq_nonneg (2*2*a + (0)), sq_nonneg (2*8*b + (0))]
  have pos : 0 < (((((2)*a)*a)+(2))+(((1)*b)*b)) := Adynatos.QuadraticIdentity.left_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) nonneg
  have grp2 : (((((2)*a)*a)+(2))+(((1)*b)*b)) % 8 = 5 := by omega
  obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
    (Adynatos.QuadraticIdentity.symbols 8 [5] (by decide) (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
  exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2] 8 (by norm_num) (by norm_num)
    (by norm_num)) hU hV
theorem AdynatosStep6 : ∀ a b : ℤ, ((1)*a*a*a + (1)*a*a + (-1)*b*b*b*b + (-1)*b + (-4) : ℤ) = 0 → False := by
  intro a b eq
  have iden : ((((1)*a)+(3))+((2)*b)) * ((((((24)+((40)*b))+(((16)*b)*b))+((-8)*a))+(((-8)*a)*b))+(((4)*a)*a)) = (((9)+((8)*b))+(((2)*b)*b)) ^ 2 + (7) * ((1)+((2)*b)) ^ 2 := by
    linear_combination ((4)) * eq
  have bez : (11 : ℤ) = (2) * (((9)+((8)*b))+(((2)*b)*b)) + ((-7)+((-2)*b)) * ((1)+((2)*b)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(7)) p = -1 → (p : ℤ) ∣ ((((1)*a)+(3))+((2)*b)) →
      (p : ℤ) ∣ ((((((24)+((40)*b))+(((16)*b)*b))+((-8)*a))+(((-8)*a)*b))+(((4)*a)*a)) → (p : ℤ) ∣ (((9)+((8)*b))+(((2)*b)*b)) → (p : ℤ) ∣ ((1)+((2)*b)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 11 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [11] 1 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl
    · norm_num at hJ
  have mem7 : ((((1)*a)+(3))+((2)*b)) % 7 ∈ [3, 6] := Adynatos.QuadraticIdentity.restrict 7
    (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-4))) (.add (.add (.mul (.lit (1)) (.var 1)) (.lit (3))) (.mul (.lit (2)) (.var 0))) [3, 6] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem7
  have hG : 0 ≤ (20) + (32)*b + (12)*b*b := by
    rcases le_or_gt b (-2) with h | h <;>
      nlinarith [sq_nonneg (b - (-2)), sq_nonneg (b - (-2) - 1)]
  have hT : 0 ≤ ((((((24)+((40)*b))+(((16)*b)*b))+((-8)*a))+(((-8)*a)*b))+(((4)*a)*a)) := by nlinarith [sq_nonneg (2*1*a + ((-2) + (-2)*b)), hG]
  have pos : 0 < ((((1)*a)+(3))+((2)*b)) := Adynatos.QuadraticIdentity.right_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) hT
  have grp7 : ((((1)*a)+(3))+((2)*b)) % 7 = 3 ∨ ((((1)*a)+(3))+((2)*b)) % 7 = 6 := by omega
  rcases grp7 with g7 | g7
  · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
      (Adynatos.QuadraticIdentity.splits (by norm_num) (by omega) 7 [3] (by norm_num)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 7] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
  · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
      (Adynatos.QuadraticIdentity.splits (by norm_num) (by omega) 7 [6] (by norm_num)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 7] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
theorem AdynatosStep7 : ∀ a b : ℤ, ((1)*a*a*a + (-1)*a*a + (-1)*b*b*b*b + (-2)*b + (-2) : ℤ) = 0 → False := by
  intro a b eq
  have iden : (((((2)*a)+(-3))+((-2)*b))+(((1)*b)*b)) * ((((((((3)+((8)*b))+((((-4)*b)*b)*b))+(((((1)*b)*b)*b)*b))+((2)*a))+(((4)*a)*b))+((((-2)*a)*b)*b))+(((4)*a)*a)) = ((((-5)+((11)*b))+(((-3)*b)*b))+((((1)*b)*b)*b)) ^ 2 + (-2) * (((3)+((-8)*b))+(((3)*b)*b)) ^ 2 := by
    linear_combination ((8)) * eq
  have bez : (116 : ℤ) = ((-265)+((123)*b)) * ((((-5)+((11)*b))+(((-3)*b)*b))+((((1)*b)*b)*b)) + (((-403)+((102)*b))+(((-41)*b)*b)) * (((3)+((-8)*b))+(((3)*b)*b)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(-2)) p = -1 → (p : ℤ) ∣ (((((2)*a)+(-3))+((-2)*b))+(((1)*b)*b)) →
      (p : ℤ) ∣ ((((((((3)+((8)*b))+((((-4)*b)*b)*b))+(((((1)*b)*b)*b)*b))+((2)*a))+(((4)*a)*b))+((((-2)*a)*b)*b))+(((4)*a)*a)) → (p : ℤ) ∣ ((((-5)+((11)*b))+(((-3)*b)*b))+((((1)*b)*b)*b)) → (p : ℤ) ∣ (((3)+((-8)*b))+(((3)*b)*b)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 116 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 29] 2 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · norm_num at hJ
    · exact Adynatos.QuadraticIdentity.exclude 29 (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (-1)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-2)) (.var 0))) (.lit (-2))) [(.add (.add (.add (.lit (-5)) (.mul (.lit (11)) (.var 0))) (.mul (.mul (.lit (-3)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0))), (.add (.add (.lit (3)) (.mul (.lit (-8)) (.var 0))) (.mul (.mul (.lit (3)) (.var 0)) (.var 0)))] [(.add (.add (.add (.mul (.lit (2)) (.var 1)) (.lit (-3))) (.mul (.lit (-2)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.add (.lit (3)) (.mul (.lit (8)) (.var 0))) (.mul (.mul (.mul (.lit (-4)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (2)) (.var 1))) (.mul (.mul (.lit (4)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.lit (-2)) (.var 1)) (.var 0)) (.var 0))) (.mul (.mul (.lit (4)) (.var 1)) (.var 1)))] b a
        (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
  have mem2 : (((((2)*a)+(-3))+((-2)*b))+(((1)*b)*b)) % 8 ∈ [3] := Adynatos.QuadraticIdentity.restrict 8
    (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (-1)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-2)) (.var 0))) (.lit (-2))) (.add (.add (.add (.mul (.lit (2)) (.var 1)) (.lit (-3))) (.mul (.lit (-2)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) [3] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem2
  have grp2 : (((((2)*a)+(-3))+((-2)*b))+(((1)*b)*b)) % 8 = 3 := by omega
  obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
    (Adynatos.QuadraticIdentity.symbols 8 [3, 5] (by decide) (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
  exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2] 8 (by norm_num) (by norm_num)
    (by norm_num)) hU hV
theorem AdynatosStep8 : ∀ a b : ℤ, ((1)*a*a*a + (1)*a*a + (-1)*b*b*b*b + (-2)*b + (2) : ℤ) = 0 → False := by
  intro a b eq
  have iden : (((((2)*a)+(-1))+((2)*b))+(((-1)*b)*b)) * (((((((((-3)+((8)*b))+(((-8)*b)*b))+((((4)*b)*b)*b))+(((((-1)*b)*b)*b)*b))+((-6)*a))+(((4)*a)*b))+((((-2)*a)*b)*b))+(((-4)*a)*a)) = ((((5)+((-3)*b))+(((3)*b)*b))+((((-1)*b)*b)*b)) ^ 2 + (-6) * ((1)+(((1)*b)*b)) ^ 2 := by
    linear_combination ((-8)) * eq
  have bez : (4 : ℤ) = ((1)+((1)*b)) * ((((5)+((-3)*b))+(((3)*b)*b))+((((-1)*b)*b)*b)) + (((-1)+((-2)*b))+(((1)*b)*b)) * ((1)+(((1)*b)*b)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(-6)) p = -1 → (p : ℤ) ∣ (((((2)*a)+(-1))+((2)*b))+(((-1)*b)*b)) →
      (p : ℤ) ∣ (((((((((-3)+((8)*b))+(((-8)*b)*b))+((((4)*b)*b)*b))+(((((-1)*b)*b)*b)*b))+((-6)*a))+(((4)*a)*b))+((((-2)*a)*b)*b))+(((-4)*a)*a)) → (p : ℤ) ∣ ((((5)+((-3)*b))+(((3)*b)*b))+((((-1)*b)*b)*b)) → (p : ℤ) ∣ ((1)+(((1)*b)*b)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 4 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2] 2 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl
    · norm_num at hJ
  have mem2 : (((((2)*a)+(-1))+((2)*b))+(((-1)*b)*b)) % 8 ∈ [1] := Adynatos.QuadraticIdentity.restrict 8
    (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-2)) (.var 0))) (.lit (2))) (.add (.add (.add (.mul (.lit (2)) (.var 1)) (.lit (-1))) (.mul (.lit (2)) (.var 0))) (.mul (.mul (.lit (-1)) (.var 0)) (.var 0))) [1] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem2
  have mem3 : (((((2)*a)+(-1))+((2)*b))+(((-1)*b)*b)) % 9 ∈ [2, 5, 6, 8] := Adynatos.QuadraticIdentity.restrict 9
    (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-2)) (.var 0))) (.lit (2))) (.add (.add (.add (.mul (.lit (2)) (.var 1)) (.lit (-1))) (.mul (.lit (2)) (.var 0))) (.mul (.mul (.lit (-1)) (.var 0)) (.var 0))) [2, 5, 6, 8] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem3
  have grp2 : (((((2)*a)+(-1))+((2)*b))+(((-1)*b)*b)) % 8 = 1 := by omega
  have grp3 : (((((2)*a)+(-1))+((2)*b))+(((-1)*b)*b)) % 3 = 2 ∨ (((((2)*a)+(-1))+((2)*b))+(((-1)*b)*b)) % 9 = 6 := by omega
  rcases grp3 with g3 | g3
  · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
      (Adynatos.QuadraticIdentity.symbols 24 [7, 17] (by decide) (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
  · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 3 (by omega) iden
      (Adynatos.QuadraticIdentity.symbols 24 [11, 13] (by decide) (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
theorem AdynatosStep9 : ∀ a b : ℤ, ((1)*a*a*a + (-1)*a*a + (1)*a*b + (-1)*b*b*b*b + (-2) : ℤ) = 0 → False := by
  intro a b eq
  have iden : (((((((1)*a)*a)+((1)*a))+(((1)*a)*b))+(1))+(((1)*b)*b)) * ((((((((((((-4)+((-4)*b))+(((32)*b)*b))+(((((-4)*b)*b)*b)*b))+((-4)*a))+(((-20)*a)*b))+((((((-4)*b)*b)*b)*b)*b))+((((-8)*a)*b)*b))+(((((-4)*a)*b)*b)*b))+((((((4)*a)*b)*b)*b)*b))+(((4)*a)*a))+((((16)*a)*a)*b)) = (((((3)+((3)*b))+(((5)*b)*b))+((((-2)*b)*b)*b))+(((((2)*b)*b)*b)*b)) ^ 2 + (-5) * ((((-1)+((1)*b))+(((1)*b)*b))+((((-2)*b)*b)*b)) ^ 2 := by
    linear_combination ((4) + (16)*b + (8)*b*b + (-4)*b*b*b + (4)*b*b*b*b + (4)*a + (16)*a*b) * eq
  have bez : (296 : ℤ) = (((55)+((-16)*b))+(((-28)*b)*b)) * (((((3)+((3)*b))+(((5)*b)*b))+((((-2)*b)*b)*b))+(((((2)*b)*b)*b)*b)) + ((((-131)+((-14)*b))+(((-2)*b)*b))+((((-28)*b)*b)*b)) * ((((-1)+((1)*b))+(((1)*b)*b))+((((-2)*b)*b)*b)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(-5)) p = -1 → (p : ℤ) ∣ (((((((1)*a)*a)+((1)*a))+(((1)*a)*b))+(1))+(((1)*b)*b)) →
      (p : ℤ) ∣ ((((((((((((-4)+((-4)*b))+(((32)*b)*b))+(((((-4)*b)*b)*b)*b))+((-4)*a))+(((-20)*a)*b))+((((((-4)*b)*b)*b)*b)*b))+((((-8)*a)*b)*b))+(((((-4)*a)*b)*b)*b))+((((((4)*a)*b)*b)*b)*b))+(((4)*a)*a))+((((16)*a)*a)*b)) → (p : ℤ) ∣ (((((3)+((3)*b))+(((5)*b)*b))+((((-2)*b)*b)*b))+(((((2)*b)*b)*b)*b)) → (p : ℤ) ∣ ((((-1)+((1)*b))+(((1)*b)*b))+((((-2)*b)*b)*b)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 296 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 37] 3 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · norm_num at hJ
    · exact Adynatos.QuadraticIdentity.exclude 37 (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (-1)) (.var 1)) (.var 1))) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.lit (-2))) [(.add (.add (.add (.add (.lit (3)) (.mul (.lit (3)) (.var 0))) (.mul (.mul (.lit (5)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (-2)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0)) (.var 0))), (.add (.add (.add (.lit (-1)) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (-2)) (.var 0)) (.var 0)) (.var 0)))] [(.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.lit (1))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.lit (-4)) (.mul (.lit (-4)) (.var 0))) (.mul (.mul (.lit (32)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-4)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-4)) (.var 1))) (.mul (.mul (.lit (-20)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.mul (.lit (-4)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (-8)) (.var 1)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-4)) (.var 1)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.mul (.lit (4)) (.var 1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.lit (4)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.lit (16)) (.var 1)) (.var 1)) (.var 0)))] b a
        (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
  have mem2 : (((((((1)*a)*a)+((1)*a))+(((1)*a)*b))+(1))+(((1)*b)*b)) % 4 ∈ [1, 3] := Adynatos.QuadraticIdentity.restrict 4
    (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (-1)) (.var 1)) (.var 1))) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.lit (-2))) (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.lit (1))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) [1, 3] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem2
  have mem5 : (((((((1)*a)*a)+((1)*a))+(((1)*a)*b))+(1))+(((1)*b)*b)) % 25 ∈ [10] := Adynatos.QuadraticIdentity.restrict 25
    (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (-1)) (.var 1)) (.var 1))) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.lit (-2))) (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.lit (1))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) [10] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem5
  have grp2 : (((((((1)*a)*a)+((1)*a))+(((1)*a)*b))+(1))+(((1)*b)*b)) % 4 = 1 ∨ (((((((1)*a)*a)+((1)*a))+(((1)*a)*b))+(1))+(((1)*b)*b)) % 4 = 3 := by omega
  have grp5 : (((((((1)*a)*a)+((1)*a))+(((1)*a)*b))+(1))+(((1)*b)*b)) % 25 = 10 := by omega
  rcases grp2 with g2 | g2
  · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 5 (by omega) iden
      (Adynatos.QuadraticIdentity.symbols 20 [3, 17] (by decide) (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 5] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
  · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 5 (by omega) iden
      (Adynatos.QuadraticIdentity.symbols 20 [7, 13] (by decide) (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 5] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
theorem AdynatosStep10 : ∀ a b : ℤ, ((1)*a*a*a + (1)*a + (-1)*b*b*b*b + (-1)*b + (6) : ℤ) = 0 → False := by
  intro a b eq
  have iden : (((((((1)*a)*a)+((-1)*a))+(5))+((-2)*b))+(((2)*b)*b)) * ((((((((((((44)+((-60)*b))+(((80)*b)*b))+((((-32)*b)*b)*b))+(((((20)*b)*b)*b)*b))+((-4)*a))+(((-4)*a)*b))+((((8)*a)*b)*b))+((((((4)*a)*b)*b)*b)*b))+(((-12)*a)*a))+((((8)*a)*a)*b))+(((((-8)*a)*a)*b)*b)) = ((((13)+((-13)*b))+(((11)*b)*b))+(((((2)*b)*b)*b)*b)) ^ 2 + (3) * ((((1)+((5)*b))+(((-5)*b)*b))+((((2)*b)*b)*b)) ^ 2 := by
    linear_combination ((8) + (-12)*b + (16)*b*b + (4)*b*b*b*b + (-12)*a + (8)*a*b + (-8)*a*b*b) * eq
  have bez : (49490 : ℤ) = (((2683)+((-2894)*b))+(((552)*b)*b)) * ((((13)+((-13)*b))+(((11)*b)*b))+(((((2)*b)*b)*b)*b)) + ((((14611)+((-554)*b))+(((1514)*b)*b))+((((-552)*b)*b)*b)) * ((((1)+((5)*b))+(((-5)*b)*b))+((((2)*b)*b)*b)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(3)) p = -1 → (p : ℤ) ∣ (((((((1)*a)*a)+((-1)*a))+(5))+((-2)*b))+(((2)*b)*b)) →
      (p : ℤ) ∣ ((((((((((((44)+((-60)*b))+(((80)*b)*b))+((((-32)*b)*b)*b))+(((((20)*b)*b)*b)*b))+((-4)*a))+(((-4)*a)*b))+((((8)*a)*b)*b))+((((((4)*a)*b)*b)*b)*b))+(((-12)*a)*a))+((((8)*a)*a)*b))+(((((-8)*a)*a)*b)*b)) → (p : ℤ) ∣ ((((13)+((-13)*b))+(((11)*b)*b))+(((((2)*b)*b)*b)*b)) → (p : ℤ) ∣ ((((1)+((5)*b))+(((-5)*b)*b))+((((2)*b)*b)*b)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 49490 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 5, 7, 101] 2 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · norm_num at hJ
    · exact Adynatos.QuadraticIdentity.exclude 5 (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (6))) [(.add (.add (.add (.lit (13)) (.mul (.lit (-13)) (.var 0))) (.mul (.mul (.lit (11)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0)) (.var 0))), (.add (.add (.add (.lit (1)) (.mul (.lit (5)) (.var 0))) (.mul (.mul (.lit (-5)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0)))] [(.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (-1)) (.var 1))) (.lit (5))) (.mul (.lit (-2)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.lit (44)) (.mul (.lit (-60)) (.var 0))) (.mul (.mul (.lit (80)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (-32)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (20)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-4)) (.var 1))) (.mul (.mul (.lit (-4)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.lit (8)) (.var 1)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.mul (.lit (4)) (.var 1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.lit (-12)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.lit (8)) (.var 1)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-8)) (.var 1)) (.var 1)) (.var 0)) (.var 0)))] b a
        (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
    · norm_num at hJ
    · exact Adynatos.QuadraticIdentity.exclude 101 (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (6))) [(.add (.add (.add (.lit (13)) (.mul (.lit (-13)) (.var 0))) (.mul (.mul (.lit (11)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0)) (.var 0))), (.add (.add (.add (.lit (1)) (.mul (.lit (5)) (.var 0))) (.mul (.mul (.lit (-5)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0)))] [(.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (-1)) (.var 1))) (.lit (5))) (.mul (.lit (-2)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.lit (44)) (.mul (.lit (-60)) (.var 0))) (.mul (.mul (.lit (80)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (-32)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (20)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-4)) (.var 1))) (.mul (.mul (.lit (-4)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.lit (8)) (.var 1)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.mul (.lit (4)) (.var 1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.lit (-12)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.lit (8)) (.var 1)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-8)) (.var 1)) (.var 1)) (.var 0)) (.var 0)))] b a
        (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
  have mem2 : (((((((1)*a)*a)+((-1)*a))+(5))+((-2)*b))+(((2)*b)*b)) % 4 ∈ [1, 3] := Adynatos.QuadraticIdentity.restrict 4
    (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (6))) (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (-1)) (.var 1))) (.lit (5))) (.mul (.lit (-2)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))) [1, 3] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem2
  have mem3 : (((((((1)*a)*a)+((-1)*a))+(5))+((-2)*b))+(((2)*b)*b)) % 9 ∈ [2, 5, 6, 8] := Adynatos.QuadraticIdentity.restrict 9
    (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (6))) (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (-1)) (.var 1))) (.lit (5))) (.mul (.lit (-2)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))) [2, 5, 6, 8] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem3
  have nonneg : 0 ≤ (((((((1)*a)*a)+((-1)*a))+(5))+((-2)*b))+(((2)*b)*b)) := by nlinarith [sq_nonneg (2*1*a + ((-1))), sq_nonneg (2*8*b + (-8))]
  have pos : 0 < (((((((1)*a)*a)+((-1)*a))+(5))+((-2)*b))+(((2)*b)*b)) := Adynatos.QuadraticIdentity.left_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) nonneg
  have grp2 : (((((((1)*a)*a)+((-1)*a))+(5))+((-2)*b))+(((2)*b)*b)) % 4 = 1 ∨ (((((((1)*a)*a)+((-1)*a))+(5))+((-2)*b))+(((2)*b)*b)) % 4 = 3 := by omega
  have grp3 : (((((((1)*a)*a)+((-1)*a))+(5))+((-2)*b))+(((2)*b)*b)) % 3 = 2 ∨ (((((((1)*a)*a)+((-1)*a))+(5))+((-2)*b))+(((2)*b)*b)) % 9 = 6 := by omega
  rcases grp2 with g2 | g2
  · rcases grp3 with g3 | g3
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 12 [5] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 3 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 12 [11] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
  · rcases grp3 with g3 | g3
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 12 [11] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 3 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 12 [5] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
theorem AdynatosStep11 : ∀ a b : ℤ, ((1)*a*a*a + (1)*a + (-1)*b*b*b*b + (-2)*b + (-4) : ℤ) = 0 → False := by
  intro a b eq
  have iden : ((((1)*a)+(2))+((-2)*b)) * ((((((5)+((-8)*b))+(((4)*b)*b))+((-2)*a))+(((2)*a)*b))+(((1)*a)*a)) = (((8)+((-4)*b))+(((1)*b)*b)) ^ 2 + (-2) * ((5)+((-2)*b)) ^ 2 := by
    linear_combination ((1)) * eq
  have bez : (17 : ℤ) = (4) * (((8)+((-4)*b))+(((1)*b)*b)) + ((-3)+((2)*b)) * ((5)+((-2)*b)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(-2)) p = -1 → (p : ℤ) ∣ ((((1)*a)+(2))+((-2)*b)) →
      (p : ℤ) ∣ ((((((5)+((-8)*b))+(((4)*b)*b))+((-2)*a))+(((2)*a)*b))+(((1)*a)*a)) → (p : ℤ) ∣ (((8)+((-4)*b))+(((1)*b)*b)) → (p : ℤ) ∣ ((5)+((-2)*b)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 17 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [17] 1 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl
    · norm_num at hJ
  have mem2 : ((((1)*a)+(2))+((-2)*b)) % 16 ∈ [6] := Adynatos.QuadraticIdentity.restrict 16
    (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-2)) (.var 0))) (.lit (-4))) (.add (.add (.mul (.lit (1)) (.var 1)) (.lit (2))) (.mul (.lit (-2)) (.var 0))) [6] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem2
  have grp2 : ((((1)*a)+(2))+((-2)*b)) % 16 = 6 := by omega
  obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 2 (by omega) iden
    (Adynatos.QuadraticIdentity.symbols 8 [3, 5] (by decide) (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
  exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2] 8 (by norm_num) (by norm_num)
    (by norm_num)) hU hV
theorem AdynatosStep12 : ∀ a b : ℤ, ((1)*a*a*a + (1)*a*b + (-1)*b*b*b*b + (1)*b + (4) : ℤ) = 0 → False := by
  intro a b eq
  have iden : (((((((1)*a)*a)+((-2)*a))+(((1)*a)*b))+(4))+(((1)*b)*b)) * ((((((((((((((24)*b)*b)+(32))+((-8)*b))+((((-4)*b)*b)*b))+(((((12)*b)*b)*b)*b))+(((-20)*a)*b))+((((((-4)*b)*b)*b)*b)*b))+((((8)*a)*b)*b))+((16)*a))+(((((-4)*a)*b)*b)*b))+((((((4)*a)*b)*b)*b)*b))+((((-12)*a)*a)*b)) = (((((-4)+((-7)*b))+(((-2)*b)*b))+((((-2)*b)*b)*b))+(((((2)*b)*b)*b)*b)) ^ 2 + (3) * (((4)+((-5)*b))+((((-2)*b)*b)*b)) ^ 2 := by
    linear_combination ((16) + (4)*b + (-4)*b*b + (-4)*b*b*b + (4)*b*b*b*b + (-12)*a*b) * eq
  have bez : (3120 : ℤ) = (((-171)+((-152)*b))+(((-94)*b)*b)) * (((((-4)+((-7)*b))+(((-2)*b)*b))+((((-2)*b)*b)*b))+(((((2)*b)*b)*b)*b)) + ((((609)+((310)*b))+(((-58)*b)*b))+((((-94)*b)*b)*b)) * (((4)+((-5)*b))+((((-2)*b)*b)*b)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(3)) p = -1 → (p : ℤ) ∣ (((((((1)*a)*a)+((-2)*a))+(((1)*a)*b))+(4))+(((1)*b)*b)) →
      (p : ℤ) ∣ ((((((((((((((24)*b)*b)+(32))+((-8)*b))+((((-4)*b)*b)*b))+(((((12)*b)*b)*b)*b))+(((-20)*a)*b))+((((((-4)*b)*b)*b)*b)*b))+((((8)*a)*b)*b))+((16)*a))+(((((-4)*a)*b)*b)*b))+((((((4)*a)*b)*b)*b)*b))+((((-12)*a)*a)*b)) → (p : ℤ) ∣ (((((-4)+((-7)*b))+(((-2)*b)*b))+((((-2)*b)*b)*b))+(((((2)*b)*b)*b)*b)) → (p : ℤ) ∣ (((4)+((-5)*b))+((((-2)*b)*b)*b)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 3120 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 3, 5, 13] 4 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · norm_num at hJ
    · norm_num at hJ
    · exact Adynatos.QuadraticIdentity.exclude 5 (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (1)) (.var 0))) (.lit (4))) [(.add (.add (.add (.add (.lit (-4)) (.mul (.lit (-7)) (.var 0))) (.mul (.mul (.lit (-2)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (-2)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0)) (.var 0))), (.add (.add (.lit (4)) (.mul (.lit (-5)) (.var 0))) (.mul (.mul (.mul (.lit (-2)) (.var 0)) (.var 0)) (.var 0)))] [(.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (-2)) (.var 1))) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.lit (4))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.lit (24)) (.var 0)) (.var 0)) (.lit (32))) (.mul (.lit (-8)) (.var 0))) (.mul (.mul (.mul (.lit (-4)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (12)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.lit (-20)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.mul (.lit (-4)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (8)) (.var 1)) (.var 0)) (.var 0))) (.mul (.lit (16)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-4)) (.var 1)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.mul (.lit (4)) (.var 1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (-12)) (.var 1)) (.var 1)) (.var 0)))] b a
        (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
    · norm_num at hJ
  have mem2 : (((((((1)*a)*a)+((-2)*a))+(((1)*a)*b))+(4))+(((1)*b)*b)) % 16 ∈ [1, 3, 4, 5, 7, 9, 11, 12, 13, 15] := Adynatos.QuadraticIdentity.restrict 16
    (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (1)) (.var 0))) (.lit (4))) (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (-2)) (.var 1))) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.lit (4))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) [1, 3, 4, 5, 7, 9, 11, 12, 13, 15] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem2
  have mem3 : (((((((1)*a)*a)+((-2)*a))+(((1)*a)*b))+(4))+(((1)*b)*b)) % 9 ∈ [2, 5, 8] := Adynatos.QuadraticIdentity.restrict 9
    (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (1)) (.var 0))) (.lit (4))) (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (-2)) (.var 1))) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.lit (4))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) [2, 5, 8] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem3
  have nonneg : 0 ≤ (((((((1)*a)*a)+((-2)*a))+(((1)*a)*b))+(4))+(((1)*b)*b)) := by nlinarith [sq_nonneg (2*1*a + ((-2) + (1)*b)), sq_nonneg (2*3*b + (4))]
  have pos : 0 < (((((((1)*a)*a)+((-2)*a))+(((1)*a)*b))+(4))+(((1)*b)*b)) := Adynatos.QuadraticIdentity.left_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) nonneg
  have grp2 : (((((((1)*a)*a)+((-2)*a))+(((1)*a)*b))+(4))+(((1)*b)*b)) % 4 = 1 ∨ (((((((1)*a)*a)+((-2)*a))+(((1)*a)*b))+(4))+(((1)*b)*b)) % 4 = 3 ∨ (((((((1)*a)*a)+((-2)*a))+(((1)*a)*b))+(4))+(((1)*b)*b)) % 16 = 4 ∨ (((((((1)*a)*a)+((-2)*a))+(((1)*a)*b))+(4))+(((1)*b)*b)) % 16 = 12 := by omega
  have grp3 : (((((((1)*a)*a)+((-2)*a))+(((1)*a)*b))+(4))+(((1)*b)*b)) % 3 = 2 := by omega
  rcases grp2 with g2 | g2 | g2 | g2
  · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
      (Adynatos.QuadraticIdentity.symbols 12 [5] (by decide) (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
  · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
      (Adynatos.QuadraticIdentity.symbols 12 [11] (by decide) (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
  · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 4 (by omega) iden
      (Adynatos.QuadraticIdentity.symbols 12 [5] (by decide) (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
  · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 4 (by omega) iden
      (Adynatos.QuadraticIdentity.symbols 12 [11] (by decide) (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
theorem AdynatosStep13 : ∀ a b : ℤ, ((1)*a*a*a + (1)*a*a + (1)*a + (-1)*b*b*b*b + (-1)*b + (-2) : ℤ) = 0 → False := by
  intro a b eq
  have iden : (((((((1)*a)*a)+(((-1)*a)*b))+(7))+((7)*b))+(((2)*b)*b)) * ((((((((((((((180)+((408)*b))+(((336)*b)*b))+((((120)*b)*b)*b))+(((((20)*b)*b)*b)*b))+((12)*a))+(((36)*a)*b))+((((32)*a)*b)*b))+((((((4)*b)*b)*b)*b)*b))+(((((8)*a)*b)*b)*b))+((((((4)*a)*b)*b)*b)*b))+(((-24)*a)*a))+((((-24)*a)*a)*b))+(((((-4)*a)*a)*b)*b)) = (((((39)+((57)*b))+(((31)*b)*b))+((((5)*b)*b)*b))+(((((2)*b)*b)*b)*b)) ^ 2 + (-21) * ((((-3)+((-1)*b))+(((1)*b)*b))+((((1)*b)*b)*b)) ^ 2 := by
    linear_combination ((36) + (84)*b + (60)*b*b + (12)*b*b*b + (4)*b*b*b*b + (-24)*a + (-24)*a*b + (-4)*a*b*b) * eq
  have bez : (948 : ℤ) = (((-35)+((28)*b))+(((1)*b)*b)) * (((((39)+((57)*b))+(((31)*b)*b))+((((5)*b)*b)*b))+(((((2)*b)*b)*b)*b)) + ((((-771)+((-44)*b))+(((-59)*b)*b))+((((-2)*b)*b)*b)) * ((((-3)+((-1)*b))+(((1)*b)*b))+((((1)*b)*b)*b)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(-21)) p = -1 → (p : ℤ) ∣ (((((((1)*a)*a)+(((-1)*a)*b))+(7))+((7)*b))+(((2)*b)*b)) →
      (p : ℤ) ∣ ((((((((((((((180)+((408)*b))+(((336)*b)*b))+((((120)*b)*b)*b))+(((((20)*b)*b)*b)*b))+((12)*a))+(((36)*a)*b))+((((32)*a)*b)*b))+((((((4)*b)*b)*b)*b)*b))+(((((8)*a)*b)*b)*b))+((((((4)*a)*b)*b)*b)*b))+(((-24)*a)*a))+((((-24)*a)*a)*b))+(((((-4)*a)*a)*b)*b)) → (p : ℤ) ∣ (((((39)+((57)*b))+(((31)*b)*b))+((((5)*b)*b)*b))+(((((2)*b)*b)*b)*b)) → (p : ℤ) ∣ ((((-3)+((-1)*b))+(((1)*b)*b))+((((1)*b)*b)*b)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 948 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 3, 79] 2 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · norm_num at hJ
    · norm_num at hJ
    · norm_num at hJ
  have mem2 : (((((((1)*a)*a)+(((-1)*a)*b))+(7))+((7)*b))+(((2)*b)*b)) % 16 ∈ [1, 3, 4, 5, 7, 9, 11, 12, 13, 15] := Adynatos.QuadraticIdentity.restrict 16
    (.add (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 1))) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-2))) (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (-1)) (.var 1)) (.var 0))) (.lit (7))) (.mul (.lit (7)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))) [1, 3, 4, 5, 7, 9, 11, 12, 13, 15] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem2
  have mem3 : (((((((1)*a)*a)+(((-1)*a)*b))+(7))+((7)*b))+(((2)*b)*b)) % 3 ∈ [2] := Adynatos.QuadraticIdentity.restrict 3
    (.add (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 1))) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-2))) (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (-1)) (.var 1)) (.var 0))) (.lit (7))) (.mul (.lit (7)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))) [2] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem3
  have mem7 : (((((((1)*a)*a)+(((-1)*a)*b))+(7))+((7)*b))+(((2)*b)*b)) % 7 ∈ [1, 4] := Adynatos.QuadraticIdentity.restrict 7
    (.add (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 1))) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-2))) (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (-1)) (.var 1)) (.var 0))) (.lit (7))) (.mul (.lit (7)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))) [1, 4] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem7
  have grp2 : (((((((1)*a)*a)+(((-1)*a)*b))+(7))+((7)*b))+(((2)*b)*b)) % 4 = 1 ∨ (((((((1)*a)*a)+(((-1)*a)*b))+(7))+((7)*b))+(((2)*b)*b)) % 4 = 3 ∨ (((((((1)*a)*a)+(((-1)*a)*b))+(7))+((7)*b))+(((2)*b)*b)) % 16 = 4 ∨ (((((((1)*a)*a)+(((-1)*a)*b))+(7))+((7)*b))+(((2)*b)*b)) % 16 = 12 := by omega
  have grp3 : (((((((1)*a)*a)+(((-1)*a)*b))+(7))+((7)*b))+(((2)*b)*b)) % 3 = 2 := by omega
  have grp7 : (((((((1)*a)*a)+(((-1)*a)*b))+(7))+((7)*b))+(((2)*b)*b)) % 7 = 1 ∨ (((((((1)*a)*a)+(((-1)*a)*b))+(7))+((7)*b))+(((2)*b)*b)) % 7 = 4 := by omega
  rcases grp2 with g2 | g2 | g2 | g2
  · rcases grp7 with g7 | g7
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 84 [29, 55] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3, 7] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 84 [31, 53] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3, 7] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
  · rcases grp7 with g7 | g7
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 84 [13, 71] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3, 7] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 84 [11, 73] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3, 7] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
  · rcases grp7 with g7 | g7
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 4 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 84 [19, 65] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3, 7] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 4 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 84 [29, 55] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3, 7] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
  · rcases grp7 with g7 | g7
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 4 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 84 [23, 61] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3, 7] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 4 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 84 [13, 71] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3, 7] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
theorem AdynatosStep14 : ∀ a b : ℤ, ((1)*a*a*a + (-1)*a + (-1)*b*b*b*b + (1)*b*b + (-1)*b + (2) : ℤ) = 0 → False := by
  intro a b eq
  have iden : (((((2)*a)+(3))+((-1)*b))+(((-1)*b)*b)) * (((((((((-20)+((24)*b))+(((20)*b)*b))+((((-8)*b)*b)*b))+(((((-4)*b)*b)*b)*b))+((24)*a))+(((-8)*a)*b))+((((-8)*a)*b)*b))+(((-16)*a)*a)) = ((((7)+((15)*b))+(((-3)*b)*b))+((((-2)*b)*b)*b)) ^ 2 + (-5) * (((3)+((5)*b))+(((-1)*b)*b)) ^ 2 := by
    linear_combination ((-32)) * eq
  have bez : (72 : ℤ) = ((-39)+((7)*b)) * ((((7)+((15)*b))+(((-3)*b)*b))+((((-2)*b)*b)*b)) + (((115)+((-13)*b))+(((-14)*b)*b)) * (((3)+((5)*b))+(((-1)*b)*b)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(-5)) p = -1 → (p : ℤ) ∣ (((((2)*a)+(3))+((-1)*b))+(((-1)*b)*b)) →
      (p : ℤ) ∣ (((((((((-20)+((24)*b))+(((20)*b)*b))+((((-8)*b)*b)*b))+(((((-4)*b)*b)*b)*b))+((24)*a))+(((-8)*a)*b))+((((-8)*a)*b)*b))+(((-16)*a)*a)) → (p : ℤ) ∣ ((((7)+((15)*b))+(((-3)*b)*b))+((((-2)*b)*b)*b)) → (p : ℤ) ∣ (((3)+((5)*b))+(((-1)*b)*b)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 72 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 3] 3 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · norm_num at hJ
    · exact Adynatos.QuadraticIdentity.exclude 3 (.add (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (-1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (2))) [(.add (.add (.add (.lit (7)) (.mul (.lit (15)) (.var 0))) (.mul (.mul (.lit (-3)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (-2)) (.var 0)) (.var 0)) (.var 0))), (.add (.add (.lit (3)) (.mul (.lit (5)) (.var 0))) (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)))] [(.add (.add (.add (.mul (.lit (2)) (.var 1)) (.lit (3))) (.mul (.lit (-1)) (.var 0))) (.mul (.mul (.lit (-1)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.add (.add (.lit (-20)) (.mul (.lit (24)) (.var 0))) (.mul (.mul (.lit (20)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (-8)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-4)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (24)) (.var 1))) (.mul (.mul (.lit (-8)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.lit (-8)) (.var 1)) (.var 0)) (.var 0))) (.mul (.mul (.lit (-16)) (.var 1)) (.var 1)))] b a
        (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
  have mem2 : (((((2)*a)+(3))+((-1)*b))+(((-1)*b)*b)) % 4 ∈ [1, 3] := Adynatos.QuadraticIdentity.restrict 4
    (.add (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (-1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (2))) (.add (.add (.add (.mul (.lit (2)) (.var 1)) (.lit (3))) (.mul (.lit (-1)) (.var 0))) (.mul (.mul (.lit (-1)) (.var 0)) (.var 0))) [1, 3] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem2
  have mem5 : (((((2)*a)+(3))+((-1)*b))+(((-1)*b)*b)) % 5 ∈ [2] := Adynatos.QuadraticIdentity.restrict 5
    (.add (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (-1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (2))) (.add (.add (.add (.mul (.lit (2)) (.var 1)) (.lit (3))) (.mul (.lit (-1)) (.var 0))) (.mul (.mul (.lit (-1)) (.var 0)) (.var 0))) [2] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem5
  have grp2 : (((((2)*a)+(3))+((-1)*b))+(((-1)*b)*b)) % 4 = 1 ∨ (((((2)*a)+(3))+((-1)*b))+(((-1)*b)*b)) % 4 = 3 := by omega
  have grp5 : (((((2)*a)+(3))+((-1)*b))+(((-1)*b)*b)) % 5 = 2 := by omega
  rcases grp2 with g2 | g2
  · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
      (Adynatos.QuadraticIdentity.symbols 20 [3, 17] (by decide) (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 5] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
  · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
      (Adynatos.QuadraticIdentity.symbols 20 [7, 13] (by decide) (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 5] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
