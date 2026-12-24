import Jump
import QuadraticIdentity
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem AdynatosStep0 : ∀ a b : ℤ, ((1)*a*a*a + (-1)*a + (-1)*b*b*b*b + (-2)*b + (2) : ℤ) = 0 → False := by
  intro a b eq
  have iden : ((((1)*a)+(4))+(((1)*b)*b)) * ((((((15)+(((8)*b)*b))+(((((1)*b)*b)*b)*b))+((-4)*a))+((((-1)*a)*b)*b))+(((1)*a)*a)) = (((-3)+((2)*b))+((((1)*b)*b)*b)) ^ 2 + (1) * (((-7)+((-1)*b))+(((-3)*b)*b)) ^ 2 := by
    linear_combination ((1)) * eq
  have bez : (66 : ℤ) = ((-29)+((3)*b)) * (((-3)+((2)*b))+((((1)*b)*b)*b)) + (((3)+((-10)*b))+(((1)*b)*b)) * (((-7)+((-1)*b))+(((-3)*b)*b)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(1)) p = -1 → (p : ℤ) ∣ ((((1)*a)+(4))+(((1)*b)*b)) →
      (p : ℤ) ∣ ((((((15)+(((8)*b)*b))+(((((1)*b)*b)*b)*b))+((-4)*a))+((((-1)*a)*b)*b))+(((1)*a)*a)) → (p : ℤ) ∣ (((-3)+((2)*b))+((((1)*b)*b)*b)) → (p : ℤ) ∣ (((-7)+((-1)*b))+(((-3)*b)*b)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 66 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 3, 11] 1 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · norm_num at hJ
    · exact Adynatos.QuadraticIdentity.exclude 3 (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (-1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-2)) (.var 0))) (.lit (2))) [(.add (.add (.lit (-3)) (.mul (.lit (2)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0))), (.add (.add (.lit (-7)) (.mul (.lit (-1)) (.var 0))) (.mul (.mul (.lit (-3)) (.var 0)) (.var 0)))] [(.add (.add (.mul (.lit (1)) (.var 1)) (.lit (4))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.lit (15)) (.mul (.mul (.lit (8)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-4)) (.var 1))) (.mul (.mul (.mul (.lit (-1)) (.var 1)) (.var 0)) (.var 0))) (.mul (.mul (.lit (1)) (.var 1)) (.var 1)))] b a
        (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
    · exact Adynatos.QuadraticIdentity.exclude 11 (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (-1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-2)) (.var 0))) (.lit (2))) [(.add (.add (.lit (-3)) (.mul (.lit (2)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0))), (.add (.add (.lit (-7)) (.mul (.lit (-1)) (.var 0))) (.mul (.mul (.lit (-3)) (.var 0)) (.var 0)))] [(.add (.add (.mul (.lit (1)) (.var 1)) (.lit (4))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.lit (15)) (.mul (.mul (.lit (8)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-4)) (.var 1))) (.mul (.mul (.mul (.lit (-1)) (.var 1)) (.var 0)) (.var 0))) (.mul (.mul (.lit (1)) (.var 1)) (.var 1)))] b a
        (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
  have mem2 : ((((1)*a)+(4))+(((1)*b)*b)) % 8 ∈ [6] := Adynatos.QuadraticIdentity.restrict 8
    (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (-1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-2)) (.var 0))) (.lit (2))) (.add (.add (.mul (.lit (1)) (.var 1)) (.lit (4))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) [6] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem2
  have hT : 0 ≤ ((((((15)+(((8)*b)*b))+(((((1)*b)*b)*b)*b))+((-4)*a))+((((-1)*a)*b)*b))+(((1)*a)*a)) := by
    rcases (show b ≤ 0 ∨ 0 ≤ b by omega) with h | h
    · have hG : 0 ≤ (44) + (24)*b*b + (3)*b*b*b*b := by
        obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ b = (0) - u :=
          ⟨(0) - b, by omega, by omega⟩
        have e : 0 ≤ ((44) + (24)*u^2 + (3)*u^4) := by positivity
        exact e.trans_eq (by ring)
      nlinarith [sq_nonneg (2*1*a + ((-4) + (-1)*b*b)), hG]
    · have hG : 0 ≤ (44) + (24)*b*b + (3)*b*b*b*b := by
        obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ b = (0) + u :=
          ⟨b - (0), by omega, by omega⟩
        have e : 0 ≤ ((44) + (24)*u^2 + (3)*u^4) := by positivity
        exact e.trans_eq (by ring)
      nlinarith [sq_nonneg (2*1*a + ((-4) + (-1)*b*b)), hG]
  have pos : 0 < ((((1)*a)+(4))+(((1)*b)*b)) := Adynatos.QuadraticIdentity.right_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) hT
  have grp2 : ((((1)*a)+(4))+(((1)*b)*b)) % 8 = 6 := by omega
  obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 2 (by omega) iden
    (Adynatos.QuadraticIdentity.symbols 4 [3] (by decide) (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
  exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2] 8 (by norm_num) (by norm_num)
    (by norm_num)) hU hV
theorem AdynatosStep1 : ∀ a b : ℤ, ((1)*a*a*a + (1)*a + (-1)*b*b*b*b + (-1)*b + (-4) : ℤ) = 0 → False := by
  intro a b eq
  have iden : ((((1)*a)+((1)*b))+(((1)*b)*b)) * (((((((4)+(((4)*b)*b))+((((8)*b)*b)*b))+(((((4)*b)*b)*b)*b))+(((-4)*a)*b))+((((-4)*a)*b)*b))+(((4)*a)*a)) = ((((-2)+((1)*b))+(((3)*b)*b))+((((2)*b)*b)*b)) ^ 2 + (3) * (((-2)+((-1)*b))+(((-1)*b)*b)) ^ 2 := by
    linear_combination ((4)) * eq
  have bez : (8 : ℤ) = ((1)*b) * ((((-2)+((1)*b))+(((3)*b)*b))+((((2)*b)*b)*b)) + (((-4)+((1)*b))+(((2)*b)*b)) * (((-2)+((-1)*b))+(((-1)*b)*b)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(3)) p = -1 → (p : ℤ) ∣ ((((1)*a)+((1)*b))+(((1)*b)*b)) →
      (p : ℤ) ∣ (((((((4)+(((4)*b)*b))+((((8)*b)*b)*b))+(((((4)*b)*b)*b)*b))+(((-4)*a)*b))+((((-4)*a)*b)*b))+(((4)*a)*a)) → (p : ℤ) ∣ ((((-2)+((1)*b))+(((3)*b)*b))+((((2)*b)*b)*b)) → (p : ℤ) ∣ (((-2)+((-1)*b))+(((-1)*b)*b)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 8 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2] 3 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl
    · norm_num at hJ
  have mem2 : ((((1)*a)+((1)*b))+(((1)*b)*b)) % 64 ∈ [1, 3, 4, 5, 7, 9, 11, 12, 13, 15, 16, 17, 19, 20, 21, 23, 25, 27, 28, 29, 31, 33, 35, 36, 37, 39, 41, 43, 44, 45, 47, 48, 49, 51, 52, 53, 55, 57, 59, 60, 61, 63] := Adynatos.QuadraticIdentity.restrict 64
    (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-4))) (.add (.add (.mul (.lit (1)) (.var 1)) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) [1, 3, 4, 5, 7, 9, 11, 12, 13, 15, 16, 17, 19, 20, 21, 23, 25, 27, 28, 29, 31, 33, 35, 36, 37, 39, 41, 43, 44, 45, 47, 48, 49, 51, 52, 53, 55, 57, 59, 60, 61, 63] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem2
  have mem3 : ((((1)*a)+((1)*b))+(((1)*b)*b)) % 3 ∈ [2] := Adynatos.QuadraticIdentity.restrict 3
    (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-4))) (.add (.add (.mul (.lit (1)) (.var 1)) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) [2] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem3
  have hT : 0 ≤ (((((((4)+(((4)*b)*b))+((((8)*b)*b)*b))+(((((4)*b)*b)*b)*b))+(((-4)*a)*b))+((((-4)*a)*b)*b))+(((4)*a)*a)) := by
    rcases (show b ≤ -1 ∨ 0 ≤ b by omega) with h | h
    · have hG : 0 ≤ (4) + (3)*b*b + (6)*b*b*b + (3)*b*b*b*b := by
        obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ b = (-1) - u :=
          ⟨(-1) - b, by omega, by omega⟩
        have e : 0 ≤ ((4) + (3)*u^2 + (6)*u^3 + (3)*u^4) := by positivity
        exact e.trans_eq (by ring)
      nlinarith [sq_nonneg (2*1*a + ((-1)*b + (-1)*b*b)), hG]
    · have hG : 0 ≤ (4) + (3)*b*b + (6)*b*b*b + (3)*b*b*b*b := by
        obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ b = (0) + u :=
          ⟨b - (0), by omega, by omega⟩
        have e : 0 ≤ ((4) + (3)*u^2 + (6)*u^3 + (3)*u^4) := by positivity
        exact e.trans_eq (by ring)
      nlinarith [sq_nonneg (2*1*a + ((-1)*b + (-1)*b*b)), hG]
  have pos : 0 < ((((1)*a)+((1)*b))+(((1)*b)*b)) := Adynatos.QuadraticIdentity.right_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) hT
  have grp2 : ((((1)*a)+((1)*b))+(((1)*b)*b)) % 4 = 1 ∨ ((((1)*a)+((1)*b))+(((1)*b)*b)) % 4 = 3 ∨ ((((1)*a)+((1)*b))+(((1)*b)*b)) % 16 = 4 ∨ ((((1)*a)+((1)*b))+(((1)*b)*b)) % 16 = 12 ∨ ((((1)*a)+((1)*b))+(((1)*b)*b)) % 64 = 16 ∨ ((((1)*a)+((1)*b))+(((1)*b)*b)) % 64 = 48 := by omega
  have grp3 : ((((1)*a)+((1)*b))+(((1)*b)*b)) % 3 = 2 := by omega
  rcases grp2 with g2 | g2 | g2 | g2 | g2 | g2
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
  · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 16 (by omega) iden
      (Adynatos.QuadraticIdentity.symbols 12 [5] (by decide) (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
  · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 16 (by omega) iden
      (Adynatos.QuadraticIdentity.symbols 12 [11] (by decide) (by omega)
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
theorem AdynatosStep3 : ∀ a b : ℤ, ((1)*a*a*a + (1)*a*a + (1)*a*b + (-1)*b*b*b*b + (-1) : ℤ) = 0 → False := by
  intro a b eq
  have iden : (((1)*a)+(((1)*b)*b)) * (((((((4)*b)+(((-4)*b)*b))+(((((4)*b)*b)*b)*b))+((4)*a))+((((-4)*a)*b)*b))+(((4)*a)*a)) = ((1)+((((2)*b)*b)*b)) ^ 2 + (3) * (-1) ^ 2 := by
    linear_combination ((4)) * eq
  have bez : (1 : ℤ) = (0:ℤ) * ((1)+((((2)*b)*b)*b)) + (-1) * (-1) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(3)) p = -1 → (p : ℤ) ∣ (((1)*a)+(((1)*b)*b)) →
      (p : ℤ) ∣ (((((((4)*b)+(((-4)*b)*b))+(((((4)*b)*b)*b)*b))+((4)*a))+((((-4)*a)*b)*b))+(((4)*a)*a)) → (p : ℤ) ∣ ((1)+((((2)*b)*b)*b)) → (p : ℤ) ∣ (-1) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 1 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [] 0 (by norm_num) (by norm_num)
    simp only [List.not_mem_nil] at hl
  have mem2 : (((1)*a)+(((1)*b)*b)) % 4 ∈ [3] := Adynatos.QuadraticIdentity.restrict 4
    (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 1))) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.lit (-1))) (.add (.mul (.lit (1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) [3] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem2
  have mem3 : (((1)*a)+(((1)*b)*b)) % 9 ∈ [6] := Adynatos.QuadraticIdentity.restrict 9
    (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 1))) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.lit (-1))) (.add (.mul (.lit (1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) [6] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem3
  have hT : 0 ≤ (((((((4)*b)+(((-4)*b)*b))+(((((4)*b)*b)*b)*b))+((4)*a))+((((-4)*a)*b)*b))+(((4)*a)*a)) := by
    rcases (show b ≤ -2 ∨ 1 ≤ b ∨ b = -1 ∨ b = 0 by omega) with h | h | h | h
    · have hG : 0 ≤ (-1) + (4)*b + (-2)*b*b + (3)*b*b*b*b := by
        obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ b = (-2) - u :=
          ⟨(-2) - b, by omega, by omega⟩
        have e : 0 ≤ ((31) + (84)*u + (70)*u^2 + (24)*u^3 + (3)*u^4) := by positivity
        exact e.trans_eq (by ring)
      nlinarith [sq_nonneg (2*1*a + ((1) + (-1)*b*b)), hG]
    · have hG : 0 ≤ (-1) + (4)*b + (-2)*b*b + (3)*b*b*b*b := by
        obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ b = (1) + u :=
          ⟨b - (1), by omega, by omega⟩
        have e : 0 ≤ ((4) + (12)*u + (16)*u^2 + (12)*u^3 + (3)*u^4) := by positivity
        exact e.trans_eq (by ring)
      nlinarith [sq_nonneg (2*1*a + ((1) + (-1)*b*b)), hG]
    · exact (Adynatos.QuadraticIdentity.off_fibre 3 (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 1))) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.lit (-1))) (-1) b a (by decide) (by decide +kernel) h eq).elim
    · exact (Adynatos.QuadraticIdentity.off_fibre 2 (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 1))) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.lit (-1))) (0) b a (by decide) (by decide +kernel) h eq).elim
  have pos : 0 < (((1)*a)+(((1)*b)*b)) := Adynatos.QuadraticIdentity.right_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) hT
  have grp2 : (((1)*a)+(((1)*b)*b)) % 4 = 3 := by omega
  have grp3 : (((1)*a)+(((1)*b)*b)) % 9 = 6 := by omega
  obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 3 (by omega) iden
    (Adynatos.QuadraticIdentity.symbols 12 [5] (by decide) (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
  exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
    (by norm_num)) hU hV
theorem AdynatosStep4 : ∀ a b : ℤ, ((1)*a*a*a + (1)*a*b + (-1)*b*b*b*b + (-1)*b + (-3) : ℤ) = 0 → False := by
  intro a b eq
  have first : ((((((((3)*a)*a)+((-1)*a))+(((6)*a)*b))+(1))+((-1)*b))+(((4)*b)*b)) % 8 ∈ [5, 7] → False := by
    intro mem2
    have iden : ((((((((3)*a)*a)+((-1)*a))+(((6)*a)*b))+(1))+((-1)*b))+(((4)*b)*b)) * (((((((((((((270)+(((-162)*b)*b))+(((((513)*b)*b)*b)*b))+((-1566)*b))+((((108)*b)*b)*b))+((756)*a))+((((270)*a)*b)*b))+((((((-486)*b)*b)*b)*b)*b))+(((54)*a)*b))+(((((-648)*a)*b)*b)*b))+((((((243)*a)*b)*b)*b)*b))+(((-54)*a)*a))+(((((648)*a)*a)*b)*b)) = (((58)+(((50)*b)*b))+(((((27)*b)*b)*b)*b)) ^ 2 + (2) * ((-44)+(((17)*b)*b)) ^ 2 := by
      linear_combination ((2322) + (-162)*b + (162)*b*b + (1944)*b*b*b + (729)*b*b*b*b + (-162)*a + (1944)*a*b*b) * eq
    have bez : (106434 : ℤ) = (289) * (((58)+(((50)*b)*b))+(((((27)*b)*b)*b)*b)) + ((-2038)+(((-459)*b)*b)) * ((-44)+(((17)*b)*b)) := by ring
    have last : ∀ p : ℕ, p.Prime → jacobiSym (-(2)) p = -1 → (p : ℤ) ∣ ((((((((3)*a)*a)+((-1)*a))+(((6)*a)*b))+(1))+((-1)*b))+(((4)*b)*b)) →
        (p : ℤ) ∣ (((((((((((((270)+(((-162)*b)*b))+(((((513)*b)*b)*b)*b))+((-1566)*b))+((((108)*b)*b)*b))+((756)*a))+((((270)*a)*b)*b))+((((((-486)*b)*b)*b)*b)*b))+(((54)*a)*b))+(((((-648)*a)*b)*b)*b))+((((((243)*a)*b)*b)*b)*b))+(((-54)*a)*a))+(((((648)*a)*a)*b)*b)) → (p : ℤ) ∣ (((58)+(((50)*b)*b))+(((((27)*b)*b)*b)*b)) → (p : ℤ) ∣ ((-44)+(((17)*b)*b)) → False := by
      intro p hp hJ hH hT hU hV
      have hN : (p : ℤ) ∣ 106434 := by
        rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
      have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 3, 73] 6 (by norm_num) (by norm_num)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · norm_num at hJ
      · norm_num at hJ
      · norm_num at hJ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem2
    have nonneg : 0 ≤ ((((((((3)*a)*a)+((-1)*a))+(((6)*a)*b))+(1))+((-1)*b))+(((4)*b)*b)) := by nlinarith [sq_nonneg (2*3*a + ((-1) + (6)*b)), sq_nonneg (2*12*b + (0))]
    have pos : 0 < ((((((((3)*a)*a)+((-1)*a))+(((6)*a)*b))+(1))+((-1)*b))+(((4)*b)*b)) := Adynatos.QuadraticIdentity.left_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) nonneg
    have grp2 : ((((((((3)*a)*a)+((-1)*a))+(((6)*a)*b))+(1))+((-1)*b))+(((4)*b)*b)) % 8 = 5 ∨ ((((((((3)*a)*a)+((-1)*a))+(((6)*a)*b))+(1))+((-1)*b))+(((4)*b)*b)) % 8 = 7 := by omega
    rcases grp2 with g2 | g2
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 8 [5] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 8 [7] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
  have second : (((((((3)*a)*a)+((4)*a))+(6))+((3)*b))+(((2)*b)*b)) % 8 ∈ [5, 7] → False := by
    intro mem2
    have iden : (((((((3)*a)*a)+((4)*a))+(6))+((3)*b))+(((2)*b)*b)) * (((((((((((648)*b)*b)+(((((-216)*b)*b)*b)*b))+((108)*b))+((81)*a))+((((-216)*a)*b)*b))+(((-81)*a)*b))+((((((243)*a)*b)*b)*b)*b))+(((-54)*a)*a))+(((((-162)*a)*a)*b)*b)) = ((((-7)+((-3)*b))+(((-32)*b)*b))+(((((27)*b)*b)*b)*b)) ^ 2 + (2) * (((4)+((-6)*b))+(((-28)*b)*b)) ^ 2 := by
      linear_combination ((27) + (-243)*b + (-1296)*b*b + (729)*b*b*b*b + (-162)*a + (-486)*a*b*b) * eq
    have bez : (345870 : ℤ) = ((-32038)+((-5516)*b)) * ((((-7)+((-3)*b))+(((-32)*b)*b))+(((((27)*b)*b)*b)*b)) + ((((30401)+((11920)*b))+(((-29754)*b)*b))+((((-5319)*b)*b)*b)) * (((4)+((-6)*b))+(((-28)*b)*b)) := by ring
    have last : ∀ p : ℕ, p.Prime → jacobiSym (-(2)) p = -1 → (p : ℤ) ∣ (((((((3)*a)*a)+((4)*a))+(6))+((3)*b))+(((2)*b)*b)) →
        (p : ℤ) ∣ (((((((((((648)*b)*b)+(((((-216)*b)*b)*b)*b))+((108)*b))+((81)*a))+((((-216)*a)*b)*b))+(((-81)*a)*b))+((((((243)*a)*b)*b)*b)*b))+(((-54)*a)*a))+(((((-162)*a)*a)*b)*b)) → (p : ℤ) ∣ ((((-7)+((-3)*b))+(((-32)*b)*b))+(((((27)*b)*b)*b)*b)) → (p : ℤ) ∣ (((4)+((-6)*b))+(((-28)*b)*b)) → False := by
      intro p hp hJ hH hT hU hV
      have hN : (p : ℤ) ∣ 345870 := by
        rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
      have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 3, 5, 7, 61] 4 (by norm_num) (by norm_num)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl
      · norm_num at hJ
      · norm_num at hJ
      · exact Adynatos.QuadraticIdentity.exclude 5 (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-3))) [(.add (.add (.add (.lit (-7)) (.mul (.lit (-3)) (.var 0))) (.mul (.mul (.lit (-32)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (27)) (.var 0)) (.var 0)) (.var 0)) (.var 0))), (.add (.add (.lit (4)) (.mul (.lit (-6)) (.var 0))) (.mul (.mul (.lit (-28)) (.var 0)) (.var 0)))] [(.add (.add (.add (.add (.mul (.mul (.lit (3)) (.var 1)) (.var 1)) (.mul (.lit (4)) (.var 1))) (.lit (6))) (.mul (.lit (3)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.lit (648)) (.var 0)) (.var 0)) (.mul (.mul (.mul (.mul (.lit (-216)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (108)) (.var 0))) (.mul (.lit (81)) (.var 1))) (.mul (.mul (.mul (.lit (-216)) (.var 1)) (.var 0)) (.var 0))) (.mul (.mul (.lit (-81)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.mul (.lit (243)) (.var 1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.lit (-54)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-162)) (.var 1)) (.var 1)) (.var 0)) (.var 0)))] b a
          (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
      · exact Adynatos.QuadraticIdentity.exclude 7 (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-3))) [(.add (.add (.add (.lit (-7)) (.mul (.lit (-3)) (.var 0))) (.mul (.mul (.lit (-32)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (27)) (.var 0)) (.var 0)) (.var 0)) (.var 0))), (.add (.add (.lit (4)) (.mul (.lit (-6)) (.var 0))) (.mul (.mul (.lit (-28)) (.var 0)) (.var 0)))] [(.add (.add (.add (.add (.mul (.mul (.lit (3)) (.var 1)) (.var 1)) (.mul (.lit (4)) (.var 1))) (.lit (6))) (.mul (.lit (3)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.lit (648)) (.var 0)) (.var 0)) (.mul (.mul (.mul (.mul (.lit (-216)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (108)) (.var 0))) (.mul (.lit (81)) (.var 1))) (.mul (.mul (.mul (.lit (-216)) (.var 1)) (.var 0)) (.var 0))) (.mul (.mul (.lit (-81)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.mul (.lit (243)) (.var 1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.lit (-54)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-162)) (.var 1)) (.var 1)) (.var 0)) (.var 0)))] b a
          (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
      · exact Adynatos.QuadraticIdentity.exclude 61 (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-3))) [(.add (.add (.add (.lit (-7)) (.mul (.lit (-3)) (.var 0))) (.mul (.mul (.lit (-32)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (27)) (.var 0)) (.var 0)) (.var 0)) (.var 0))), (.add (.add (.lit (4)) (.mul (.lit (-6)) (.var 0))) (.mul (.mul (.lit (-28)) (.var 0)) (.var 0)))] [(.add (.add (.add (.add (.mul (.mul (.lit (3)) (.var 1)) (.var 1)) (.mul (.lit (4)) (.var 1))) (.lit (6))) (.mul (.lit (3)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.lit (648)) (.var 0)) (.var 0)) (.mul (.mul (.mul (.mul (.lit (-216)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (108)) (.var 0))) (.mul (.lit (81)) (.var 1))) (.mul (.mul (.mul (.lit (-216)) (.var 1)) (.var 0)) (.var 0))) (.mul (.mul (.lit (-81)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.mul (.lit (243)) (.var 1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.lit (-54)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-162)) (.var 1)) (.var 1)) (.var 0)) (.var 0)))] b a
          (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem2
    have nonneg : 0 ≤ (((((((3)*a)*a)+((4)*a))+(6))+((3)*b))+(((2)*b)*b)) := by nlinarith [sq_nonneg (2*3*a + ((4))), sq_nonneg (2*24*b + (36))]
    have pos : 0 < (((((((3)*a)*a)+((4)*a))+(6))+((3)*b))+(((2)*b)*b)) := Adynatos.QuadraticIdentity.left_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) nonneg
    have grp2 : (((((((3)*a)*a)+((4)*a))+(6))+((3)*b))+(((2)*b)*b)) % 8 = 5 ∨ (((((((3)*a)*a)+((4)*a))+(6))+((3)*b))+(((2)*b)*b)) % 8 = 7 := by omega
    rcases grp2 with g2 | g2
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 8 [5] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 8 [7] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
  exact (Adynatos.QuadraticIdentity.restrict_or 8 (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-3))) (.add (.add (.add (.add (.add (.mul (.mul (.lit (3)) (.var 1)) (.var 1)) (.mul (.lit (-1)) (.var 1))) (.mul (.mul (.lit (6)) (.var 1)) (.var 0))) (.lit (1))) (.mul (.lit (-1)) (.var 0))) (.mul (.mul (.lit (4)) (.var 0)) (.var 0))) (.add (.add (.add (.add (.mul (.mul (.lit (3)) (.var 1)) (.var 1)) (.mul (.lit (4)) (.var 1))) (.lit (6))) (.mul (.lit (3)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0)))
    [5, 7] [5, 7] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq).elim first second
theorem AdynatosStep5 : ∀ a b : ℤ, ((1)*a*a*a + (1)*a*b + (-1)*b*b*b*b + (1)*b + (3) : ℤ) = 0 → False := by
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
theorem AdynatosStep6 : ∀ a b : ℤ, ((1)*a*a*a + (1)*a*b + (-1)*b*b*b*b + (-1)*b + (3) : ℤ) = 0 → False := by
  intro a b eq
  have iden : ((((2)*a)+(3))+(((2)*b)*b)) * (((((((18)+((8)*b))+(((24)*b)*b))+(((((8)*b)*b)*b)*b))+((-12)*a))+((((-8)*a)*b)*b))+(((8)*a)*a)) = (((2)+((10)*b))+((((4)*b)*b)*b)) ^ 2 + (2) * ((-1)+(((-2)*b)*b)) ^ 2 := by
    linear_combination ((16)) * eq
  have bez : (18 : ℤ) = ((1)+((-4)*b)) * (((2)+((10)*b))+((((4)*b)*b)*b)) + (((-16)+((2)*b))+(((-8)*b)*b)) * ((-1)+(((-2)*b)*b)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(2)) p = -1 → (p : ℤ) ∣ ((((2)*a)+(3))+(((2)*b)*b)) →
      (p : ℤ) ∣ (((((((18)+((8)*b))+(((24)*b)*b))+(((((8)*b)*b)*b)*b))+((-12)*a))+((((-8)*a)*b)*b))+(((8)*a)*a)) → (p : ℤ) ∣ (((2)+((10)*b))+((((4)*b)*b)*b)) → (p : ℤ) ∣ ((-1)+(((-2)*b)*b)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 18 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 3] 2 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · norm_num at hJ
    · norm_num at hJ
  have mem2 : ((((2)*a)+(3))+(((2)*b)*b)) % 8 ∈ [5] := Adynatos.QuadraticIdentity.restrict 8
    (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (3))) (.add (.add (.mul (.lit (2)) (.var 1)) (.lit (3))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))) [5] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem2
  have hT : 0 ≤ (((((((18)+((8)*b))+(((24)*b)*b))+(((((8)*b)*b)*b)*b))+((-12)*a))+((((-8)*a)*b)*b))+(((8)*a)*a)) := by
    rcases (show b ≤ -1 ∨ 0 ≤ b by omega) with h | h
    · have hG : 0 ≤ (108) + (64)*b + (144)*b*b + (48)*b*b*b*b := by
        obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ b = (-1) - u :=
          ⟨(-1) - b, by omega, by omega⟩
        have e : 0 ≤ ((236) + (416)*u + (432)*u^2 + (192)*u^3 + (48)*u^4) := by positivity
        exact e.trans_eq (by ring)
      nlinarith [sq_nonneg (2*4*a + ((-6) + (-4)*b*b)), hG]
    · have hG : 0 ≤ (108) + (64)*b + (144)*b*b + (48)*b*b*b*b := by
        obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ b = (0) + u :=
          ⟨b - (0), by omega, by omega⟩
        have e : 0 ≤ ((108) + (64)*u + (144)*u^2 + (48)*u^4) := by positivity
        exact e.trans_eq (by ring)
      nlinarith [sq_nonneg (2*4*a + ((-6) + (-4)*b*b)), hG]
  have pos : 0 < ((((2)*a)+(3))+(((2)*b)*b)) := Adynatos.QuadraticIdentity.right_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) hT
  have grp2 : ((((2)*a)+(3))+(((2)*b)*b)) % 8 = 5 := by omega
  obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
    (Adynatos.QuadraticIdentity.symbols 8 [5] (by decide) (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
  exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2] 8 (by norm_num) (by norm_num)
    (by norm_num)) hU hV
theorem AdynatosStep7 : ∀ a b : ℤ, ((1)*a*a*a + (1)*a*b + (1)*a + (-1)*b*b*b*b + (1)*b + (-1) : ℤ) = 0 → False := by
  intro a b eq
  have iden : (((4)*a)+(((1)*b)*b)) * (((((16)+((16)*b))+(((((1)*b)*b)*b)*b))+((((-4)*a)*b)*b))+(((16)*a)*a)) = (((8)+((-4)*b))+((((1)*b)*b)*b)) ^ 2 + (2) * (((6)*b)*b) ^ 2 := by
    linear_combination ((64)) * eq
  have bez : (96 : ℤ) = ((12)+((6)*b)) * (((8)+((-4)*b))+((((1)*b)*b)*b)) + (((4)+((-2)*b))+(((-1)*b)*b)) * (((6)*b)*b) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(2)) p = -1 → (p : ℤ) ∣ (((4)*a)+(((1)*b)*b)) →
      (p : ℤ) ∣ (((((16)+((16)*b))+(((((1)*b)*b)*b)*b))+((((-4)*a)*b)*b))+(((16)*a)*a)) → (p : ℤ) ∣ (((8)+((-4)*b))+((((1)*b)*b)*b)) → (p : ℤ) ∣ (((6)*b)*b) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 96 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 3] 5 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · norm_num at hJ
    · norm_num at hJ
  have mem2 : (((4)*a)+(((1)*b)*b)) % 8 ∈ [5] := Adynatos.QuadraticIdentity.restrict 8
    (.add (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (1)) (.var 0))) (.lit (-1))) (.add (.mul (.lit (4)) (.var 1)) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) [5] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem2
  have hT : 0 ≤ (((((16)+((16)*b))+(((((1)*b)*b)*b)*b))+((((-4)*a)*b)*b))+(((16)*a)*a)) := by
    rcases (show b ≤ -3 ∨ 0 ≤ b ∨ b = -2 ∨ b = -1 by omega) with h | h | h | h
    · have hG : 0 ≤ (1024) + (1024)*b + (48)*b*b*b*b := by
        obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ b = (-3) - u :=
          ⟨(-3) - b, by omega, by omega⟩
        have e : 0 ≤ ((1840) + (4160)*u + (2592)*u^2 + (576)*u^3 + (48)*u^4) := by positivity
        exact e.trans_eq (by ring)
      nlinarith [sq_nonneg (2*16*a + ((-4)*b*b)), hG]
    · have hG : 0 ≤ (1024) + (1024)*b + (48)*b*b*b*b := by
        obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ b = (0) + u :=
          ⟨b - (0), by omega, by omega⟩
        have e : 0 ≤ ((1024) + (1024)*u + (48)*u^4) := by positivity
        exact e.trans_eq (by ring)
      nlinarith [sq_nonneg (2*16*a + ((-4)*b*b)), hG]
    · exact (Adynatos.QuadraticIdentity.off_fibre 2 (.add (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (1)) (.var 0))) (.lit (-1))) (-2) b a (by decide) (by decide +kernel) h eq).elim
    · exact (Adynatos.QuadraticIdentity.off_fibre 7 (.add (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (1)) (.var 0))) (.lit (-1))) (-1) b a (by decide) (by decide +kernel) h eq).elim
  have pos : 0 < (((4)*a)+(((1)*b)*b)) := Adynatos.QuadraticIdentity.right_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) hT
  have grp2 : (((4)*a)+(((1)*b)*b)) % 8 = 5 := by omega
  obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
    (Adynatos.QuadraticIdentity.symbols 8 [5] (by decide) (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
  exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2] 8 (by norm_num) (by norm_num)
    (by norm_num)) hU hV
theorem AdynatosStep8 : ∀ a b : ℤ, ((1)*a*a*a + (1)*a*a + (-1)*b*b*b*b + (-1)*b + (-4) : ℤ) = 0 → False := by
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
theorem AdynatosStep9 : ∀ a b : ℤ, ((1)*a*a*a + (-1)*a*a + (-1)*b*b*b*b + (-2)*b + (-2) : ℤ) = 0 → False := by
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
theorem AdynatosStep10 : ∀ a b : ℤ, ((1)*a*a*a + (1)*a*a + (-1)*b*b*b*b + (-2)*b + (2) : ℤ) = 0 → False := by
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
theorem AdynatosStep11 : ∀ a b : ℤ, ((1)*a*a*a + (-1)*a*a + (1)*a*b + (-1)*b*b*b*b + (-2) : ℤ) = 0 → False := by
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
theorem AdynatosStep12 : ∀ a b : ℤ, ((1)*a*a*a + (1)*a + (-1)*b*b*b*b + (-1)*b + (-6) : ℤ) = 0 → False := by
  intro a b eq
  have first : ((((1)*a)+(2))+((-2)*b)) % 49 ∈ [35] → False := by
    intro mem7
    have iden : ((((1)*a)+(2))+((-2)*b)) * ((((((20)+((-32)*b))+(((16)*b)*b))+((-8)*a))+(((8)*a)*b))+(((4)*a)*a)) = (((1)+((-8)*b))+(((2)*b)*b)) ^ 2 + (7) * ((3)+((-2)*b)) ^ 2 := by
      linear_combination ((4)) * eq
    have bez : (13 : ℤ) = (-2) * (((1)+((-8)*b))+(((2)*b)*b)) + ((5)+((-2)*b)) * ((3)+((-2)*b)) := by ring
    have last : ∀ p : ℕ, p.Prime → jacobiSym (-(7)) p = -1 → (p : ℤ) ∣ ((((1)*a)+(2))+((-2)*b)) →
        (p : ℤ) ∣ ((((((20)+((-32)*b))+(((16)*b)*b))+((-8)*a))+(((8)*a)*b))+(((4)*a)*a)) → (p : ℤ) ∣ (((1)+((-8)*b))+(((2)*b)*b)) → (p : ℤ) ∣ ((3)+((-2)*b)) → False := by
      intro p hp hJ hH hT hU hV
      have hN : (p : ℤ) ∣ 13 := by
        rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
      have hl := Adynatos.QuadraticIdentity.bounded hp hN [13] 1 (by norm_num) (by norm_num)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl
      · exact Adynatos.QuadraticIdentity.exclude 13 (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-6))) [(.add (.add (.lit (1)) (.mul (.lit (-8)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))), (.add (.lit (3)) (.mul (.lit (-2)) (.var 0)))] [(.add (.add (.mul (.lit (1)) (.var 1)) (.lit (2))) (.mul (.lit (-2)) (.var 0))), (.add (.add (.add (.add (.add (.lit (20)) (.mul (.lit (-32)) (.var 0))) (.mul (.mul (.lit (16)) (.var 0)) (.var 0))) (.mul (.lit (-8)) (.var 1))) (.mul (.mul (.lit (8)) (.var 1)) (.var 0))) (.mul (.mul (.lit (4)) (.var 1)) (.var 1)))] b a
          (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem7
    have hG : 0 ≤ (16) + (-24)*b + (12)*b*b := by
      rcases le_or_gt b (1) with h | h <;>
        nlinarith [sq_nonneg (b - (1)), sq_nonneg (b - (1) - 1)]
    have hT : 0 ≤ ((((((20)+((-32)*b))+(((16)*b)*b))+((-8)*a))+(((8)*a)*b))+(((4)*a)*a)) := by nlinarith [sq_nonneg (2*1*a + ((-2) + (2)*b)), hG]
    have pos : 0 < ((((1)*a)+(2))+((-2)*b)) := Adynatos.QuadraticIdentity.right_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) hT
    have grp7 : ((((1)*a)+(2))+((-2)*b)) % 49 = 35 := by omega
    obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 7 (by omega) iden
      (Adynatos.QuadraticIdentity.splits (by norm_num) (by omega) 7 [5] (by norm_num)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 7] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
  have second : (((((2)*a)+(-2))+((-2)*b))+(((1)*b)*b)) % 49 ∈ [6, 13, 20, 27, 34, 41, 48] → False := by
    intro mem7
    have iden : (((((2)*a)+(-2))+((-2)*b))+(((1)*b)*b)) * ((((((((8)+((8)*b))+((((-4)*b)*b)*b))+(((((1)*b)*b)*b)*b))+((4)*a))+(((4)*a)*b))+((((-2)*a)*b)*b))+(((4)*a)*a)) = ((((-2)+((-1)*b))+(((-3)*b)*b))+((((1)*b)*b)*b)) ^ 2 + (7) * (((2)+((-1)*b))+(((-1)*b)*b)) ^ 2 := by
      linear_combination ((8)) * eq
    have bez : (20 : ℤ) = ((-3)+((-1)*b)) * ((((-2)+((-1)*b))+(((-3)*b)*b))+((((1)*b)*b)*b)) + (((7)+((1)*b))+(((-1)*b)*b)) * (((2)+((-1)*b))+(((-1)*b)*b)) := by ring
    have last : ∀ p : ℕ, p.Prime → jacobiSym (-(7)) p = -1 → (p : ℤ) ∣ (((((2)*a)+(-2))+((-2)*b))+(((1)*b)*b)) →
        (p : ℤ) ∣ ((((((((8)+((8)*b))+((((-4)*b)*b)*b))+(((((1)*b)*b)*b)*b))+((4)*a))+(((4)*a)*b))+((((-2)*a)*b)*b))+(((4)*a)*a)) → (p : ℤ) ∣ ((((-2)+((-1)*b))+(((-3)*b)*b))+((((1)*b)*b)*b)) → (p : ℤ) ∣ (((2)+((-1)*b))+(((-1)*b)*b)) → False := by
      intro p hp hJ hH hT hU hV
      have hN : (p : ℤ) ∣ 20 := by
        rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
      have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 5] 2 (by norm_num) (by norm_num)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · norm_num at hJ
      · exact Adynatos.QuadraticIdentity.exclude 5 (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-6))) [(.add (.add (.add (.lit (-2)) (.mul (.lit (-1)) (.var 0))) (.mul (.mul (.lit (-3)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0))), (.add (.add (.lit (2)) (.mul (.lit (-1)) (.var 0))) (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)))] [(.add (.add (.add (.mul (.lit (2)) (.var 1)) (.lit (-2))) (.mul (.lit (-2)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.add (.lit (8)) (.mul (.lit (8)) (.var 0))) (.mul (.mul (.mul (.lit (-4)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (4)) (.var 1))) (.mul (.mul (.lit (4)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.lit (-2)) (.var 1)) (.var 0)) (.var 0))) (.mul (.mul (.lit (4)) (.var 1)) (.var 1)))] b a
          (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem7
    have hT : 0 ≤ ((((((((8)+((8)*b))+((((-4)*b)*b)*b))+(((((1)*b)*b)*b)*b))+((4)*a))+(((4)*a)*b))+((((-2)*a)*b)*b))+(((4)*a)*a)) := by
      rcases (show b ≤ -1 ∨ 3 ≤ b ∨ b = 0 ∨ b = 1 ∨ b = 2 by omega) with h | h | h | h | h
      · have hG : 0 ≤ (112) + (96)*b + (-48)*b*b*b + (12)*b*b*b*b := by
          obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ b = (-1) - u :=
            ⟨(-1) - b, by omega, by omega⟩
          have e : 0 ≤ ((76) + (96)*u + (216)*u^2 + (96)*u^3 + (12)*u^4) := by positivity
          exact e.trans_eq (by ring)
        nlinarith [sq_nonneg (2*4*a + ((4) + (4)*b + (-2)*b*b)), hG]
      · have hG : 0 ≤ (112) + (96)*b + (-48)*b*b*b + (12)*b*b*b*b := by
          obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ b = (3) + u :=
            ⟨b - (3), by omega, by omega⟩
          have e : 0 ≤ ((76) + (96)*u + (216)*u^2 + (96)*u^3 + (12)*u^4) := by positivity
          exact e.trans_eq (by ring)
        nlinarith [sq_nonneg (2*4*a + ((4) + (4)*b + (-2)*b*b)), hG]
      · exact (Adynatos.QuadraticIdentity.off_fibre 5 (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-6))) (0) b a (by decide) (by decide +kernel) h eq).elim
      · exact (Adynatos.QuadraticIdentity.off_fibre 7 (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-6))) (1) b a (by decide) (by decide +kernel) h eq).elim
      · exact (Adynatos.QuadraticIdentity.off_fibre 5 (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-6))) (2) b a (by decide) (by decide +kernel) h eq).elim
    have pos : 0 < (((((2)*a)+(-2))+((-2)*b))+(((1)*b)*b)) := Adynatos.QuadraticIdentity.right_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) hT
    have grp7 : (((((2)*a)+(-2))+((-2)*b))+(((1)*b)*b)) % 7 = 6 := by omega
    obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
      (Adynatos.QuadraticIdentity.splits (by norm_num) (by omega) 7 [6] (by norm_num)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 7] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
  exact (Adynatos.QuadraticIdentity.restrict_or 49 (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-6))) (.add (.add (.mul (.lit (1)) (.var 1)) (.lit (2))) (.mul (.lit (-2)) (.var 0))) (.add (.add (.add (.mul (.lit (2)) (.var 1)) (.lit (-2))) (.mul (.lit (-2)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0)))
    [35] [6, 13, 20, 27, 34, 41, 48] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq).elim first second
theorem AdynatosStep13 : ∀ a b : ℤ, ((1)*a*a*a + (1)*a + (-1)*b*b*b*b + (-1)*b + (6) : ℤ) = 0 → False := by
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
theorem AdynatosStep14 : ∀ a b : ℤ, ((1)*a*a*a + (1)*a + (-1)*b*b*b*b + (-2)*b + (-4) : ℤ) = 0 → False := by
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
theorem AdynatosStep15 : ∀ a b : ℤ, ((1)*a*a*a + (1)*a*b + (-1)*b*b*b*b + (-1)*b + (-4) : ℤ) = 0 → False := by
  intro a b eq
  have first : (((((((1)*a)*a)+((2)*a))+(3))+((1)*b))+(((1)*b)*b)) % 8 ∈ [1, 3, 5, 7] → False := by
    intro mem2
    have iden : (((((((1)*a)*a)+((2)*a))+(3))+((1)*b))+(((1)*b)*b)) * ((((((((((4)+(((24)*b)*b))+(((((-4)*b)*b)*b)*b))+((8)*b))+((-8)*a))+((((-8)*a)*b)*b))+(((-4)*a)*b))+((((((4)*a)*b)*b)*b)*b))+(((4)*a)*a))+(((((-4)*a)*a)*b)*b)) = ((((-1)*b)+(((-5)*b)*b))+(((((2)*b)*b)*b)*b)) ^ 2 + (3) * (((-2)+((-1)*b))+(((-1)*b)*b)) ^ 2 := by
      linear_combination ((-4)*b + (-16)*b*b + (4)*b*b*b*b + (4)*a + (-4)*a*b*b) * eq
    have bez : (128 : ℤ) = ((2)+((-5)*b)) * ((((-1)*b)+(((-5)*b)*b))+(((((2)*b)*b)*b)*b)) + ((((-64)+((31)*b))+(((14)*b)*b))+((((-10)*b)*b)*b)) * (((-2)+((-1)*b))+(((-1)*b)*b)) := by ring
    have last : ∀ p : ℕ, p.Prime → jacobiSym (-(3)) p = -1 → (p : ℤ) ∣ (((((((1)*a)*a)+((2)*a))+(3))+((1)*b))+(((1)*b)*b)) →
        (p : ℤ) ∣ ((((((((((4)+(((24)*b)*b))+(((((-4)*b)*b)*b)*b))+((8)*b))+((-8)*a))+((((-8)*a)*b)*b))+(((-4)*a)*b))+((((((4)*a)*b)*b)*b)*b))+(((4)*a)*a))+(((((-4)*a)*a)*b)*b)) → (p : ℤ) ∣ ((((-1)*b)+(((-5)*b)*b))+(((((2)*b)*b)*b)*b)) → (p : ℤ) ∣ (((-2)+((-1)*b))+(((-1)*b)*b)) → False := by
      intro p hp hJ hH hT hU hV
      have hN : (p : ℤ) ∣ 128 := by
        rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
      have hl := Adynatos.QuadraticIdentity.bounded hp hN [2] 7 (by norm_num) (by norm_num)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl
      · norm_num at hJ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem2
    have mem3 : (((((((1)*a)*a)+((2)*a))+(3))+((1)*b))+(((1)*b)*b)) % 9 ∈ [2, 5, 8] := Adynatos.QuadraticIdentity.restrict 9
      (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-4))) (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (2)) (.var 1))) (.lit (3))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) [2, 5, 8] [b, a] (by decide)
      (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem3
    have nonneg : 0 ≤ (((((((1)*a)*a)+((2)*a))+(3))+((1)*b))+(((1)*b)*b)) := by nlinarith [sq_nonneg (2*1*a + ((2))), sq_nonneg (2*4*b + (4))]
    have pos : 0 < (((((((1)*a)*a)+((2)*a))+(3))+((1)*b))+(((1)*b)*b)) := Adynatos.QuadraticIdentity.left_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) nonneg
    have grp2 : (((((((1)*a)*a)+((2)*a))+(3))+((1)*b))+(((1)*b)*b)) % 4 = 1 ∨ (((((((1)*a)*a)+((2)*a))+(3))+((1)*b))+(((1)*b)*b)) % 4 = 3 := by omega
    have grp3 : (((((((1)*a)*a)+((2)*a))+(3))+((1)*b))+(((1)*b)*b)) % 3 = 2 := by omega
    rcases grp2 with g2 | g2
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
  have second : ((((2)*a)+(3))+((4)*b)) % 8 ∈ [3, 5] → False := by
    intro mem2
    have iden : ((((2)*a)+(3))+((4)*b)) * ((((((18)+((56)*b))+(((32)*b)*b))+((-12)*a))+(((-16)*a)*b))+(((8)*a)*a)) = (((8)+((16)*b))+(((4)*b)*b)) ^ 2 + (6) * (-3) ^ 2 := by
      linear_combination ((16)) * eq
    have bez : (3 : ℤ) = (0:ℤ) * (((8)+((16)*b))+(((4)*b)*b)) + (-1) * (-3) := by ring
    have last : ∀ p : ℕ, p.Prime → jacobiSym (-(6)) p = -1 → (p : ℤ) ∣ ((((2)*a)+(3))+((4)*b)) →
        (p : ℤ) ∣ ((((((18)+((56)*b))+(((32)*b)*b))+((-12)*a))+(((-16)*a)*b))+(((8)*a)*a)) → (p : ℤ) ∣ (((8)+((16)*b))+(((4)*b)*b)) → (p : ℤ) ∣ (-3) → False := by
      intro p hp hJ hH hT hU hV
      have hN : (p : ℤ) ∣ 3 := by
        rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
      have hl := Adynatos.QuadraticIdentity.bounded hp hN [3] 1 (by norm_num) (by norm_num)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl
      · norm_num at hJ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem2
    have mem3 : ((((2)*a)+(3))+((4)*b)) % 9 ∈ [1, 4, 7] := Adynatos.QuadraticIdentity.restrict 9
      (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-4))) (.add (.add (.mul (.lit (2)) (.var 1)) (.lit (3))) (.mul (.lit (4)) (.var 0))) [1, 4, 7] [b, a] (by decide)
      (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem3
    have hT : 0 ≤ ((((((18)+((56)*b))+(((32)*b)*b))+((-12)*a))+(((-16)*a)*b))+(((8)*a)*a)) := by
      rcases (show b ≤ -2 ∨ 0 ≤ b ∨ b = -1 by omega) with h | h | h
      · have hG : 0 ≤ (108) + (352)*b + (192)*b*b := by
          obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ b = (-2) - u :=
            ⟨(-2) - b, by omega, by omega⟩
          have e : 0 ≤ ((172) + (416)*u + (192)*u^2) := by positivity
          exact e.trans_eq (by ring)
        nlinarith [sq_nonneg (2*4*a + ((-6) + (-8)*b)), hG]
      · have hG : 0 ≤ (108) + (352)*b + (192)*b*b := by
          obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ b = (0) + u :=
            ⟨b - (0), by omega, by omega⟩
          have e : 0 ≤ ((108) + (352)*u + (192)*u^2) := by positivity
          exact e.trans_eq (by ring)
        nlinarith [sq_nonneg (2*4*a + ((-6) + (-8)*b)), hG]
      · exact (Adynatos.QuadraticIdentity.off_fibre 3 (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-4))) (-1) b a (by decide) (by decide +kernel) h eq).elim
    have pos : 0 < ((((2)*a)+(3))+((4)*b)) := Adynatos.QuadraticIdentity.right_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) hT
    have grp2 : ((((2)*a)+(3))+((4)*b)) % 8 = 3 ∨ ((((2)*a)+(3))+((4)*b)) % 8 = 5 := by omega
    have grp3 : ((((2)*a)+(3))+((4)*b)) % 3 = 1 := by omega
    rcases grp2 with g2 | g2
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 24 [19] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 24 [13] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
  exact (Adynatos.QuadraticIdentity.restrict_or 8 (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-4))) (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (2)) (.var 1))) (.lit (3))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) (.add (.add (.mul (.lit (2)) (.var 1)) (.lit (3))) (.mul (.lit (4)) (.var 0)))
    [1, 3, 5, 7] [3, 5] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq).elim first second
theorem AdynatosStep16 : ∀ a b : ℤ, ((1)*a*a*a + (1)*a*b + (-1)*b*b*b*b + (1)*b + (4) : ℤ) = 0 → False := by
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
theorem AdynatosStep17 : ∀ a b : ℤ, ((1)*a*a*a + (1)*a*a + (1)*a + (-1)*b*b*b*b + (-1)*b + (-2) : ℤ) = 0 → False := by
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
theorem AdynatosStep18 : ∀ a b : ℤ, ((1)*a*a*a + (1)*a*a + (-1)*a + (-1)*b*b*b*b + (-1)*b + (-2) : ℤ) = 0 → False := by
  intro a b eq
  have iden : ((((2)*a)+(2))+((1)*b)) * (((((-128)+((64)*b))+(((32)*b)*b))+(((-64)*a)*b))+(((128)*a)*a)) = (((2)+((1)*b))+(((16)*b)*b)) ^ 2 + (7) * ((-6)+((-3)*b)) ^ 2 := by
    linear_combination ((256)) * eq
  have bez : (192 : ℤ) = (3) * (((2)+((1)*b))+(((16)*b)*b)) + ((-31)+((16)*b)) * ((-6)+((-3)*b)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(7)) p = -1 → (p : ℤ) ∣ ((((2)*a)+(2))+((1)*b)) →
      (p : ℤ) ∣ (((((-128)+((64)*b))+(((32)*b)*b))+(((-64)*a)*b))+(((128)*a)*a)) → (p : ℤ) ∣ (((2)+((1)*b))+(((16)*b)*b)) → (p : ℤ) ∣ ((-6)+((-3)*b)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 192 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 3] 6 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · norm_num at hJ
    · exact Adynatos.QuadraticIdentity.exclude 3 (.add (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 1))) (.mul (.lit (-1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-2))) [(.add (.add (.lit (2)) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.lit (16)) (.var 0)) (.var 0))), (.add (.lit (-6)) (.mul (.lit (-3)) (.var 0)))] [(.add (.add (.mul (.lit (2)) (.var 1)) (.lit (2))) (.mul (.lit (1)) (.var 0))), (.add (.add (.add (.add (.lit (-128)) (.mul (.lit (64)) (.var 0))) (.mul (.mul (.lit (32)) (.var 0)) (.var 0))) (.mul (.mul (.lit (-64)) (.var 1)) (.var 0))) (.mul (.mul (.lit (128)) (.var 1)) (.var 1)))] b a
        (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
  have mem7 : ((((2)*a)+(2))+((1)*b)) % 7 ∈ [3, 5] := Adynatos.QuadraticIdentity.restrict 7
    (.add (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 1))) (.mul (.lit (-1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-2))) (.add (.add (.mul (.lit (2)) (.var 1)) (.lit (2))) (.mul (.lit (1)) (.var 0))) [3, 5] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem7
  have hT : 0 ≤ (((((-128)+((64)*b))+(((32)*b)*b))+(((-64)*a)*b))+(((128)*a)*a)) := by
    rcases (show b ≤ -4 ∨ 2 ≤ b ∨ b = -3 ∨ b = -2 ∨ b = -1 ∨ b = 0 ∨ b = 1 by omega) with h | h | h | h | h | h | h
    · have hG : 0 ≤ (-64) + (32)*b + (12)*b*b := by
        obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ b = (-4) - u :=
          ⟨(-4) - b, by omega, by omega⟩
        have e : 0 ≤ ((64)*u + (12)*u^2) := by positivity
        exact e.trans_eq (by ring)
      nlinarith [sq_nonneg (2*4*a + ((-2)*b)), hG]
    · have hG : 0 ≤ (-64) + (32)*b + (12)*b*b := by
        obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ b = (2) + u :=
          ⟨b - (2), by omega, by omega⟩
        have e : 0 ≤ ((48) + (80)*u + (12)*u^2) := by positivity
        exact e.trans_eq (by ring)
      nlinarith [sq_nonneg (2*4*a + ((-2)*b)), hG]
    · exact (Adynatos.QuadraticIdentity.off_fibre 3 (.add (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 1))) (.mul (.lit (-1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-2))) (-3) b a (by decide) (by decide +kernel) h eq).elim
    · exact (Adynatos.QuadraticIdentity.off_fibre 7 (.add (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 1))) (.mul (.lit (-1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-2))) (-2) b a (by decide) (by decide +kernel) h eq).elim
    · exact (Adynatos.QuadraticIdentity.off_fibre 3 (.add (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 1))) (.mul (.lit (-1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-2))) (-1) b a (by decide) (by decide +kernel) h eq).elim
    · exact (Adynatos.QuadraticIdentity.off_fibre 3 (.add (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 1))) (.mul (.lit (-1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-2))) (0) b a (by decide) (by decide +kernel) h eq).elim
    · exact (Adynatos.QuadraticIdentity.off_fibre 5 (.add (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 1)) (.var 1))) (.mul (.lit (-1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-2))) (1) b a (by decide) (by decide +kernel) h eq).elim
  have pos : 0 < ((((2)*a)+(2))+((1)*b)) := Adynatos.QuadraticIdentity.right_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) hT
  have grp7 : ((((2)*a)+(2))+((1)*b)) % 7 = 3 ∨ ((((2)*a)+(2))+((1)*b)) % 7 = 5 := by omega
  rcases grp7 with g7 | g7
  · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
      (Adynatos.QuadraticIdentity.splits (by norm_num) (by omega) 7 [3] (by norm_num)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 7] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
  · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
      (Adynatos.QuadraticIdentity.splits (by norm_num) (by omega) 7 [5] (by norm_num)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 7] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
theorem AdynatosStep19 : ∀ a b : ℤ, ((1)*a*a*a + (-1)*a + (-1)*b*b*b*b + (1)*b*b + (-1)*b + (-2) : ℤ) = 0 → False := by
  intro a b eq
  have first : ((((1)*a)+((1)*b))+(((1)*b)*b)) % 7 ∈ [5, 6] → False := by
    intro mem7
    have iden : ((((1)*a)+((1)*b))+(((1)*b)*b)) * (((((((-4)+(((4)*b)*b))+((((8)*b)*b)*b))+(((((4)*b)*b)*b)*b))+(((-4)*a)*b))+((((-4)*a)*b)*b))+(((4)*a)*a)) = (((1)+(((3)*b)*b))+((((2)*b)*b)*b)) ^ 2 + (7) * ((-1)+(((1)*b)*b)) ^ 2 := by
      linear_combination ((4)) * eq
    have bez : (6 : ℤ) = ((2)+((-1)*b)) * (((1)+(((3)*b)*b))+((((2)*b)*b)*b)) + (((-4)+((-1)*b))+(((2)*b)*b)) * ((-1)+(((1)*b)*b)) := by ring
    have last : ∀ p : ℕ, p.Prime → jacobiSym (-(7)) p = -1 → (p : ℤ) ∣ ((((1)*a)+((1)*b))+(((1)*b)*b)) →
        (p : ℤ) ∣ (((((((-4)+(((4)*b)*b))+((((8)*b)*b)*b))+(((((4)*b)*b)*b)*b))+(((-4)*a)*b))+((((-4)*a)*b)*b))+(((4)*a)*a)) → (p : ℤ) ∣ (((1)+(((3)*b)*b))+((((2)*b)*b)*b)) → (p : ℤ) ∣ ((-1)+(((1)*b)*b)) → False := by
      intro p hp hJ hH hT hU hV
      have hN : (p : ℤ) ∣ 6 := by
        rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
      have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 3] 1 (by norm_num) (by norm_num)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · norm_num at hJ
      · exact Adynatos.QuadraticIdentity.exclude 3 (.add (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (-1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-2))) [(.add (.add (.lit (1)) (.mul (.mul (.lit (3)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0))), (.add (.lit (-1)) (.mul (.mul (.lit (1)) (.var 0)) (.var 0)))] [(.add (.add (.mul (.lit (1)) (.var 1)) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.lit (-4)) (.mul (.mul (.lit (4)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (8)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (4)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.lit (-4)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.lit (-4)) (.var 1)) (.var 0)) (.var 0))) (.mul (.mul (.lit (4)) (.var 1)) (.var 1)))] b a
          (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem7
    have hT : 0 ≤ (((((((-4)+(((4)*b)*b))+((((8)*b)*b)*b))+(((((4)*b)*b)*b)*b))+(((-4)*a)*b))+((((-4)*a)*b)*b))+(((4)*a)*a)) := by
      rcases (show b ≤ -2 ∨ 1 ≤ b ∨ b = -1 ∨ b = 0 by omega) with h | h | h | h
      · have hG : 0 ≤ (-4) + (3)*b*b + (6)*b*b*b + (3)*b*b*b*b := by
          obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ b = (-2) - u :=
            ⟨(-2) - b, by omega, by omega⟩
          have e : 0 ≤ ((8) + (36)*u + (39)*u^2 + (18)*u^3 + (3)*u^4) := by positivity
          exact e.trans_eq (by ring)
        nlinarith [sq_nonneg (2*1*a + ((-1)*b + (-1)*b*b)), hG]
      · have hG : 0 ≤ (-4) + (3)*b*b + (6)*b*b*b + (3)*b*b*b*b := by
          obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ b = (1) + u :=
            ⟨b - (1), by omega, by omega⟩
          have e : 0 ≤ ((8) + (36)*u + (39)*u^2 + (18)*u^3 + (3)*u^4) := by positivity
          exact e.trans_eq (by ring)
        nlinarith [sq_nonneg (2*1*a + ((-1)*b + (-1)*b*b)), hG]
      · exact (Adynatos.QuadraticIdentity.off_fibre 2 (.add (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (-1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-2))) (-1) b a (by decide) (by decide +kernel) h eq).elim
      · exact (Adynatos.QuadraticIdentity.off_fibre 3 (.add (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (-1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-2))) (0) b a (by decide) (by decide +kernel) h eq).elim
    have pos : 0 < ((((1)*a)+((1)*b))+(((1)*b)*b)) := Adynatos.QuadraticIdentity.right_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) hT
    have grp7 : ((((1)*a)+((1)*b))+(((1)*b)*b)) % 7 = 5 ∨ ((((1)*a)+((1)*b))+(((1)*b)*b)) % 7 = 6 := by omega
    rcases grp7 with g7 | g7
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
        (Adynatos.QuadraticIdentity.splits (by norm_num) (by omega) 7 [5] (by norm_num)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 7] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
        (Adynatos.QuadraticIdentity.splits (by norm_num) (by omega) 7 [6] (by norm_num)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 7] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
  have second : ((((8)*a)+(2))+((3)*b)) % 7 ∈ [3, 5] → False := by
    intro mem7
    have iden : ((((8)*a)+(2))+((3)*b)) * ((((((-122880)+((24576)*b))+(((18432)*b)*b))+((-32768)*a))+(((-49152)*a)*b))+(((131072)*a)*a)) = (((-502)+((27)*b))+(((1024)*b)*b)) ^ 2 + (7) * ((-478)+((-113)*b)) ^ 2 := by
      linear_combination ((1048576)) * eq
    have bez : (226099200 : ℤ) = (12769) * (((-502)+((27)*b))+(((1024)*b)*b)) + ((-486421)+((115712)*b)) * ((-478)+((-113)*b)) := by ring
    have last : ∀ p : ℕ, p.Prime → jacobiSym (-(7)) p = -1 → (p : ℤ) ∣ ((((8)*a)+(2))+((3)*b)) →
        (p : ℤ) ∣ ((((((-122880)+((24576)*b))+(((18432)*b)*b))+((-32768)*a))+(((-49152)*a)*b))+(((131072)*a)*a)) → (p : ℤ) ∣ (((-502)+((27)*b))+(((1024)*b)*b)) → (p : ℤ) ∣ ((-478)+((-113)*b)) → False := by
      intro p hp hJ hH hT hU hV
      have hN : (p : ℤ) ∣ 226099200 := by
        rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
      have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 3, 5, 23] 17 (by norm_num) (by norm_num)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl
      · norm_num at hJ
      · exact Adynatos.QuadraticIdentity.exclude 3 (.add (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (-1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-2))) [(.add (.add (.lit (-502)) (.mul (.lit (27)) (.var 0))) (.mul (.mul (.lit (1024)) (.var 0)) (.var 0))), (.add (.lit (-478)) (.mul (.lit (-113)) (.var 0)))] [(.add (.add (.mul (.lit (8)) (.var 1)) (.lit (2))) (.mul (.lit (3)) (.var 0))), (.add (.add (.add (.add (.add (.lit (-122880)) (.mul (.lit (24576)) (.var 0))) (.mul (.mul (.lit (18432)) (.var 0)) (.var 0))) (.mul (.lit (-32768)) (.var 1))) (.mul (.mul (.lit (-49152)) (.var 1)) (.var 0))) (.mul (.mul (.lit (131072)) (.var 1)) (.var 1)))] b a
          (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
      · exact Adynatos.QuadraticIdentity.exclude 5 (.add (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (-1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-2))) [(.add (.add (.lit (-502)) (.mul (.lit (27)) (.var 0))) (.mul (.mul (.lit (1024)) (.var 0)) (.var 0))), (.add (.lit (-478)) (.mul (.lit (-113)) (.var 0)))] [(.add (.add (.mul (.lit (8)) (.var 1)) (.lit (2))) (.mul (.lit (3)) (.var 0))), (.add (.add (.add (.add (.add (.lit (-122880)) (.mul (.lit (24576)) (.var 0))) (.mul (.mul (.lit (18432)) (.var 0)) (.var 0))) (.mul (.lit (-32768)) (.var 1))) (.mul (.mul (.lit (-49152)) (.var 1)) (.var 0))) (.mul (.mul (.lit (131072)) (.var 1)) (.var 1)))] b a
          (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
      · norm_num at hJ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem7
    have hT : 0 ≤ ((((((-122880)+((24576)*b))+(((18432)*b)*b))+((-32768)*a))+(((-49152)*a)*b))+(((131072)*a)*a)) := by
      rcases (show b ≤ -4 ∨ 3 ≤ b ∨ b = -3 ∨ b = -2 ∨ b = -1 ∨ b = 0 ∨ b = 1 ∨ b = 2 by omega) with h | h | h | h | h | h | h | h
      · have hG : 0 ≤ (-15616) + (2304)*b + (1728)*b*b := by
          obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ b = (-4) - u :=
            ⟨(-4) - b, by omega, by omega⟩
          have e : 0 ≤ ((2816) + (11520)*u + (1728)*u^2) := by positivity
          exact e.trans_eq (by ring)
        nlinarith [sq_nonneg (2*64*a + ((-16) + (-24)*b)), hG]
      · have hG : 0 ≤ (-15616) + (2304)*b + (1728)*b*b := by
          obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ b = (3) + u :=
            ⟨b - (3), by omega, by omega⟩
          have e : 0 ≤ ((6848) + (12672)*u + (1728)*u^2) := by positivity
          exact e.trans_eq (by ring)
        nlinarith [sq_nonneg (2*64*a + ((-16) + (-24)*b)), hG]
      · exact (Adynatos.QuadraticIdentity.off_fibre 2 (.add (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (-1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-2))) (-3) b a (by decide) (by decide +kernel) h eq).elim
      · exact (Adynatos.QuadraticIdentity.off_fibre 5 (.add (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (-1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-2))) (-2) b a (by decide) (by decide +kernel) h eq).elim
      · exact (Adynatos.QuadraticIdentity.off_fibre 2 (.add (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (-1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-2))) (-1) b a (by decide) (by decide +kernel) h eq).elim
      · exact (Adynatos.QuadraticIdentity.off_fibre 3 (.add (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (-1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-2))) (0) b a (by decide) (by decide +kernel) h eq).elim
      · exact (Adynatos.QuadraticIdentity.off_fibre 2 (.add (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (-1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-2))) (1) b a (by decide) (by decide +kernel) h eq).elim
      · exact (Adynatos.QuadraticIdentity.off_fibre 3 (.add (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (-1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-2))) (2) b a (by decide) (by decide +kernel) h eq).elim
    have pos : 0 < ((((8)*a)+(2))+((3)*b)) := Adynatos.QuadraticIdentity.right_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) hT
    have grp7 : ((((8)*a)+(2))+((3)*b)) % 7 = 3 ∨ ((((8)*a)+(2))+((3)*b)) % 7 = 5 := by omega
    rcases grp7 with g7 | g7
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
        (Adynatos.QuadraticIdentity.splits (by norm_num) (by omega) 7 [3] (by norm_num)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 7] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
        (Adynatos.QuadraticIdentity.splits (by norm_num) (by omega) 7 [5] (by norm_num)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 7] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
  exact (Adynatos.QuadraticIdentity.restrict_or 7 (.add (.add (.add (.add (.add (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1)) (.mul (.lit (-1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) (.mul (.lit (-1)) (.var 0))) (.lit (-2))) (.add (.add (.mul (.lit (1)) (.var 1)) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) (.add (.add (.mul (.lit (8)) (.var 1)) (.lit (2))) (.mul (.lit (3)) (.var 0)))
    [5, 6] [3, 5] [b, a] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq).elim first second
theorem AdynatosStep20 : ∀ a b : ℤ, ((1)*a*a*a + (-1)*a + (-1)*b*b*b*b + (1)*b*b + (-1)*b + (2) : ℤ) = 0 → False := by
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
