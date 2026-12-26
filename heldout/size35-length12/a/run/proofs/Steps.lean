import Jump
import QuadraticIdentity
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem AdynatosStep0 : ∀ a b : ℤ, ((1)*a*a*a*a + (1)*a*b + (1)*a + (1)*b*b*b + (2)*b + (1) : ℤ) = 0 → False := by
  intro a b eq
  have iden : ((((2)*b)+(1))+(((1)*a)*a)) * (((((((9)+((4)*a))+(((2)*a)*a))+(((((1)*a)*a)*a)*a))+((-2)*b))+((((-2)*a)*a)*b))+(((4)*b)*b)) = (((-3)*a)+((((1)*a)*a)*a)) ^ 2 + (1) * (((1)+((-2)*a))+(((-1)*a)*a)) ^ 2 := by
    linear_combination ((8)) * eq
  have bez : (4 : ℤ) = ((-3)+((-1)*a)) * (((-3)*a)+((((1)*a)*a)*a)) + (((4)+((-1)*a))+(((-1)*a)*a)) * (((1)+((-2)*a))+(((-1)*a)*a)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(1)) p = -1 → (p : ℤ) ∣ ((((2)*b)+(1))+(((1)*a)*a)) →
      (p : ℤ) ∣ (((((((9)+((4)*a))+(((2)*a)*a))+(((((1)*a)*a)*a)*a))+((-2)*b))+((((-2)*a)*a)*b))+(((4)*b)*b)) → (p : ℤ) ∣ (((-3)*a)+((((1)*a)*a)*a)) → (p : ℤ) ∣ (((1)+((-2)*a))+(((-1)*a)*a)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 4 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2] 2 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl
    · norm_num at hJ
  have mem2 : ((((2)*b)+(1))+(((1)*a)*a)) % 4 ∈ [3] := Adynatos.QuadraticIdentity.restrict 4
    (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (2)) (.var 1))) (.lit (1))) (.add (.add (.mul (.lit (2)) (.var 1)) (.lit (1))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) [3] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have hT : 0 ≤ (((((((9)+((4)*a))+(((2)*a)*a))+(((((1)*a)*a)*a)*a))+((-2)*b))+((((-2)*a)*a)*b))+(((4)*b)*b)) := by
    rcases (show a ≤ -1 ∨ 0 ≤ a by omega) with h | h
    · have hG : 0 ≤ (140) + (64)*a + (24)*a*a + (12)*a*a*a*a := by
        obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ a = (-1) - u :=
          ⟨(-1) - a, by omega, by omega⟩
        have e : 0 ≤ ((112) + (32)*u + (96)*u^2 + (48)*u^3 + (12)*u^4) := by positivity
        exact e.trans_eq (by ring)
      nlinarith [sq_nonneg (2*4*b + ((-2) + (-2)*a*a)), hG]
    · have hG : 0 ≤ (140) + (64)*a + (24)*a*a + (12)*a*a*a*a := by
        obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ a = (0) + u :=
          ⟨a - (0), by omega, by omega⟩
        have e : 0 ≤ ((140) + (64)*u + (24)*u^2 + (12)*u^4) := by positivity
        exact e.trans_eq (by ring)
      nlinarith [sq_nonneg (2*4*b + ((-2) + (-2)*a*a)), hG]
  have pos : 0 < ((((2)*b)+(1))+(((1)*a)*a)) := Adynatos.QuadraticIdentity.right_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) hT
  have grp2 : ((((2)*b)+(1))+(((1)*a)*a)) % 4 = 3 := by
    generalize ((((2)*b)+(1))+(((1)*a)*a)) % 4 = r at mem2 ⊢
    revert r; decide +kernel
  obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
    (Adynatos.QuadraticIdentity.symbols 4 [3] (by decide) (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
  exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2] 8 (by norm_num) (by norm_num)
    (by norm_num)) hU hV
theorem AdynatosStep1 : ∀ a b : ℤ, ((1)*a*a*a*a + (2)*a + (1)*b*b*b + (1)*b*b + (1)*b + (-1) : ℤ) = 0 → False := by
  intro a b eq
  have iden : (((((1)*b)*b)+(1))+(((2)*a)*a)) * ((((((((((((3)*a)*a)*a)*a)+(2))+((-2)*a))+(((2)*a)*a))+((2)*b))+(((-2)*a)*b))+((((((-1)*a)*a)*a)*a)*b))+(((((-2)*a)*a)*b)*b)) = ((((-2)+((2)*a))+(((2)*a)*a))+(((((1)*a)*a)*a)*a)) ^ 2 + (1) * (((-4)*a)+(((2)*a)*a)) ^ 2 := by
    linear_combination ((2) + (-2)*a + (2)*a*a + (-1)*a*a*a*a + (-2)*a*a*b) * eq
  have bez : (52 : ℤ) = ((-26)+((14)*a)) * ((((-2)+((2)*a))+(((2)*a)*a))+(((((1)*a)*a)*a)*a)) + ((((-20)+((-16)*a))+(((-1)*a)*a))+((((-7)*a)*a)*a)) * (((-4)*a)+(((2)*a)*a)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(1)) p = -1 → (p : ℤ) ∣ (((((1)*b)*b)+(1))+(((2)*a)*a)) →
      (p : ℤ) ∣ ((((((((((((3)*a)*a)*a)*a)+(2))+((-2)*a))+(((2)*a)*a))+((2)*b))+(((-2)*a)*b))+((((((-1)*a)*a)*a)*a)*b))+(((((-2)*a)*a)*b)*b)) → (p : ℤ) ∣ ((((-2)+((2)*a))+(((2)*a)*a))+(((((1)*a)*a)*a)*a)) → (p : ℤ) ∣ (((-4)*a)+(((2)*a)*a)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 52 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 13] 2 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · norm_num at hJ
    · norm_num at hJ
  have mem2 : (((((1)*b)*b)+(1))+(((2)*a)*a)) % 4 ∈ [3] := Adynatos.QuadraticIdentity.restrict 4
    (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.lit (2)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.mul (.lit (1)) (.var 1)) (.var 1))) (.mul (.lit (1)) (.var 1))) (.lit (-1))) (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.lit (1))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))) [3] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have nonneg : 0 ≤ (((((1)*b)*b)+(1))+(((2)*a)*a)) := by nlinarith [sq_nonneg (2*1*b + (0)), sq_nonneg (2*8*a + (0))]
  have pos : 0 < (((((1)*b)*b)+(1))+(((2)*a)*a)) := Adynatos.QuadraticIdentity.left_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) nonneg
  have grp2 : (((((1)*b)*b)+(1))+(((2)*a)*a)) % 4 = 3 := by
    generalize (((((1)*b)*b)+(1))+(((2)*a)*a)) % 4 = r at mem2 ⊢
    revert r; decide +kernel
  obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
    (Adynatos.QuadraticIdentity.symbols 4 [3] (by decide) (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
  exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2] 8 (by norm_num) (by norm_num)
    (by norm_num)) hU hV
theorem AdynatosStep2 : ∀ a b : ℤ, ((1)*a*a*a*a + (1)*a*b + (-1)*a + (1)*b*b*b + (-1)*b + (3) : ℤ) = 0 → False := by
  intro a b eq
  have first : ((((((1)*b)*b)+(1))+((1)*a))+(((2)*a)*a)) % 9 ∈ [2, 5, 6, 8] → False := by
    intro mem3
    have iden : ((((((1)*b)*b)+(1))+((1)*a))+(((2)*a)*a)) * ((((((((4)+(((8)*a)*a))+(((((4)*a)*a)*a)*a))+((-3)*b))+(((1)*a)*b))+((((((-1)*a)*a)*a)*a)*b))+(((-2)*b)*b))+(((((-2)*a)*a)*b)*b)) = ((((-1)+((1)*a))+(((4)*a)*a))+(((((1)*a)*a)*a)*a)) ^ 2 + (3) * ((-2)+(((-2)*a)*a)) ^ 2 := by
      linear_combination ((-3) + (1)*a + (-1)*a*a*a*a + (-2)*b + (-2)*a*a*b) * eq
    have bez : (34 : ℤ) = ((-8)+((-2)*a)) * ((((-1)+((1)*a))+(((4)*a)*a))+(((((1)*a)*a)*a)*a)) + ((((-13)+((-3)*a))+(((-4)*a)*a))+((((-1)*a)*a)*a)) * ((-2)+(((-2)*a)*a)) := by ring
    have last : ∀ p : ℕ, p.Prime → jacobiSym (-(3)) p = -1 → (p : ℤ) ∣ ((((((1)*b)*b)+(1))+((1)*a))+(((2)*a)*a)) →
        (p : ℤ) ∣ ((((((((4)+(((8)*a)*a))+(((((4)*a)*a)*a)*a))+((-3)*b))+(((1)*a)*b))+((((((-1)*a)*a)*a)*a)*b))+(((-2)*b)*b))+(((((-2)*a)*a)*b)*b)) → (p : ℤ) ∣ ((((-1)+((1)*a))+(((4)*a)*a))+(((((1)*a)*a)*a)*a)) → (p : ℤ) ∣ ((-2)+(((-2)*a)*a)) → False := by
      intro p hp hJ hH hT hU hV
      have hN : (p : ℤ) ∣ 34 := by
        rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
      have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 17] 1 (by norm_num) (by norm_num)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · norm_num at hJ
      · exact Adynatos.QuadraticIdentity.exclude 17 (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.lit (-1)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (-1)) (.var 1))) (.lit (3))) [(.add (.add (.add (.lit (-1)) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.lit (4)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))), (.add (.lit (-2)) (.mul (.mul (.lit (-2)) (.var 0)) (.var 0)))] [(.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.lit (1))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.add (.lit (4)) (.mul (.mul (.lit (8)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (4)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-3)) (.var 1))) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 1))) (.mul (.mul (.lit (-2)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-2)) (.var 0)) (.var 0)) (.var 1)) (.var 1)))] a b
          (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
    have mem2 : ((((((1)*b)*b)+(1))+((1)*a))+(((2)*a)*a)) % 4 ∈ [1, 3] := Adynatos.QuadraticIdentity.restrict 4
      (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.lit (-1)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (-1)) (.var 1))) (.lit (3))) (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.lit (1))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))) [1, 3] [a, b] (by decide)
      (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
    have nonneg : 0 ≤ ((((((1)*b)*b)+(1))+((1)*a))+(((2)*a)*a)) := by nlinarith [sq_nonneg (2*1*b + (0)), sq_nonneg (2*8*a + (4))]
    have pos : 0 < ((((((1)*b)*b)+(1))+((1)*a))+(((2)*a)*a)) := Adynatos.QuadraticIdentity.left_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) nonneg
    have grp2 : ((((((1)*b)*b)+(1))+((1)*a))+(((2)*a)*a)) % 4 = 1 ∨ ((((((1)*b)*b)+(1))+((1)*a))+(((2)*a)*a)) % 4 = 3 := by
      generalize ((((((1)*b)*b)+(1))+((1)*a))+(((2)*a)*a)) % 4 = r at mem2 ⊢
      revert r; decide +kernel
    have grp3 : ((((((1)*b)*b)+(1))+((1)*a))+(((2)*a)*a)) % 3 = 2 ∨ ((((((1)*b)*b)+(1))+((1)*a))+(((2)*a)*a)) % 9 = 6 := by
      rw [← Int.emod_emod_of_dvd ((((((1)*b)*b)+(1))+((1)*a))+(((2)*a)*a)) (by norm_num : (3:ℤ) ∣ 9)]
      generalize ((((((1)*b)*b)+(1))+((1)*a))+(((2)*a)*a)) % 9 = r at mem3 ⊢
      revert r; decide +kernel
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
  have second : ((((((((1)*b)*b)+((1)*b))+(((-2)*a)*b))+(2))+((-1)*a))+(((2)*a)*a)) % 9 ∈ [2, 5, 6, 8] → False := by
    intro mem3
    have iden : ((((((((1)*b)*b)+((1)*b))+(((-2)*a)*b))+(2))+((-1)*a))+(((2)*a)*a)) * ((((((((((((((11)+((-14)*a))+(((10)*a)*a))+((((-4)*a)*a)*a))+(((((5)*a)*a)*a)*a))+((-5)*b))+(((6)*a)*b))+((((-4)*a)*a)*b))+((((((-2)*a)*a)*a)*a)*a))+(((((4)*a)*a)*a)*b))+((((((-1)*a)*a)*a)*a)*b))+(((-2)*b)*b))+((((-2)*a)*b)*b))+(((((2)*a)*a)*b)*b)) = (((((-4)+((11)*a))+(((-3)*a)*a))+((((-2)*a)*a)*a))+(((((1)*a)*a)*a)*a)) ^ 2 + (3) * ((((3)+((1)*a))+(((-5)*a)*a))+((((2)*a)*a)*a)) ^ 2 := by
      linear_combination ((-7) + (8)*a + (2)*a*a + (-1)*a*a*a*a + (-2)*b + (-2)*a*b + (2)*a*a*b) * eq
    have bez : (455 : ℤ) = (((58)+((123)*a))+(((-58)*a)*a)) * (((((-4)+((11)*a))+(((-3)*a)*a))+((((-2)*a)*a)*a))+(((((1)*a)*a)*a)*a)) + ((((229)+((-125)*a))+(((-47)*a)*a))+((((29)*a)*a)*a)) * ((((3)+((1)*a))+(((-5)*a)*a))+((((2)*a)*a)*a)) := by ring
    have last : ∀ p : ℕ, p.Prime → jacobiSym (-(3)) p = -1 → (p : ℤ) ∣ ((((((((1)*b)*b)+((1)*b))+(((-2)*a)*b))+(2))+((-1)*a))+(((2)*a)*a)) →
        (p : ℤ) ∣ ((((((((((((((11)+((-14)*a))+(((10)*a)*a))+((((-4)*a)*a)*a))+(((((5)*a)*a)*a)*a))+((-5)*b))+(((6)*a)*b))+((((-4)*a)*a)*b))+((((((-2)*a)*a)*a)*a)*a))+(((((4)*a)*a)*a)*b))+((((((-1)*a)*a)*a)*a)*b))+(((-2)*b)*b))+((((-2)*a)*b)*b))+(((((2)*a)*a)*b)*b)) → (p : ℤ) ∣ (((((-4)+((11)*a))+(((-3)*a)*a))+((((-2)*a)*a)*a))+(((((1)*a)*a)*a)*a)) → (p : ℤ) ∣ ((((3)+((1)*a))+(((-5)*a)*a))+((((2)*a)*a)*a)) → False := by
      intro p hp hJ hH hT hU hV
      have hN : (p : ℤ) ∣ 455 := by
        rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
      have hl := Adynatos.QuadraticIdentity.bounded hp hN [5, 7, 13] 1 (by norm_num) (by norm_num)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact Adynatos.QuadraticIdentity.exclude 5 (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.lit (-1)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (-1)) (.var 1))) (.lit (3))) [(.add (.add (.add (.add (.lit (-4)) (.mul (.lit (11)) (.var 0))) (.mul (.mul (.lit (-3)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (-2)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))), (.add (.add (.add (.lit (3)) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.lit (-5)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0)))] [(.add (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.lit (-2)) (.var 0)) (.var 1))) (.lit (2))) (.mul (.lit (-1)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.lit (11)) (.mul (.lit (-14)) (.var 0))) (.mul (.mul (.lit (10)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (-4)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (5)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-5)) (.var 1))) (.mul (.mul (.lit (6)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (-4)) (.var 0)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.mul (.mul (.lit (-2)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (4)) (.var 0)) (.var 0)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 1))) (.mul (.mul (.lit (-2)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.lit (-2)) (.var 0)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 1)) (.var 1)))] a b
          (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
      · norm_num at hJ
      · norm_num at hJ
    have mem2 : ((((((((1)*b)*b)+((1)*b))+(((-2)*a)*b))+(2))+((-1)*a))+(((2)*a)*a)) % 4 ∈ [1, 3] := Adynatos.QuadraticIdentity.restrict 4
      (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.lit (-1)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (-1)) (.var 1))) (.lit (3))) (.add (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.lit (-2)) (.var 0)) (.var 1))) (.lit (2))) (.mul (.lit (-1)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))) [1, 3] [a, b] (by decide)
      (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
    have nonneg : 0 ≤ ((((((((1)*b)*b)+((1)*b))+(((-2)*a)*b))+(2))+((-1)*a))+(((2)*a)*a)) := by nlinarith [sq_nonneg (2*1*b + ((1) + (-2)*a)), sq_nonneg (2*4*a + (0))]
    have pos : 0 < ((((((((1)*b)*b)+((1)*b))+(((-2)*a)*b))+(2))+((-1)*a))+(((2)*a)*a)) := Adynatos.QuadraticIdentity.left_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) nonneg
    have grp2 : ((((((((1)*b)*b)+((1)*b))+(((-2)*a)*b))+(2))+((-1)*a))+(((2)*a)*a)) % 4 = 1 ∨ ((((((((1)*b)*b)+((1)*b))+(((-2)*a)*b))+(2))+((-1)*a))+(((2)*a)*a)) % 4 = 3 := by
      generalize ((((((((1)*b)*b)+((1)*b))+(((-2)*a)*b))+(2))+((-1)*a))+(((2)*a)*a)) % 4 = r at mem2 ⊢
      revert r; decide +kernel
    have grp3 : ((((((((1)*b)*b)+((1)*b))+(((-2)*a)*b))+(2))+((-1)*a))+(((2)*a)*a)) % 3 = 2 ∨ ((((((((1)*b)*b)+((1)*b))+(((-2)*a)*b))+(2))+((-1)*a))+(((2)*a)*a)) % 9 = 6 := by
      rw [← Int.emod_emod_of_dvd ((((((((1)*b)*b)+((1)*b))+(((-2)*a)*b))+(2))+((-1)*a))+(((2)*a)*a)) (by norm_num : (3:ℤ) ∣ 9)]
      generalize ((((((((1)*b)*b)+((1)*b))+(((-2)*a)*b))+(2))+((-1)*a))+(((2)*a)*a)) % 9 = r at mem3 ⊢
      revert r; decide +kernel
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
  exact (Adynatos.QuadraticIdentity.restrict_or 9 (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.lit (-1)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (-1)) (.var 1))) (.lit (3))) (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.lit (1))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))) (.add (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.lit (-2)) (.var 0)) (.var 1))) (.lit (2))) (.mul (.lit (-1)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0)))
    [2, 5, 6, 8] [2, 5, 6, 8] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq).elim first second
theorem AdynatosStep3 : ∀ a b : ℤ, ((1)*a*a*a*a + (2)*a + (1)*b*b*b + (3)*b + (-1) : ℤ) = 0 → False := by
  intro a b eq
  have iden : ((((1)*b)+(-2))+((-2)*a)) * ((((((-7)+((-8)*a))+(((-4)*a)*a))+((-2)*b))+(((-2)*a)*b))+(((-1)*b)*b)) = (((-4)+((-4)*a))+(((-1)*a)*a)) ^ 2 + (-3) * (1) ^ 2 := by
    linear_combination ((-1)) * eq
  have bez : (1 : ℤ) = (0:ℤ) * (((-4)+((-4)*a))+(((-1)*a)*a)) + (1) * (1) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(-3)) p = -1 → (p : ℤ) ∣ ((((1)*b)+(-2))+((-2)*a)) →
      (p : ℤ) ∣ ((((((-7)+((-8)*a))+(((-4)*a)*a))+((-2)*b))+(((-2)*a)*b))+(((-1)*b)*b)) → (p : ℤ) ∣ (((-4)+((-4)*a))+(((-1)*a)*a)) → (p : ℤ) ∣ (1) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 1 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [] 0 (by norm_num) (by norm_num)
    simp only [List.not_mem_nil] at hl
  have mem2 : ((((1)*b)+(-2))+((-2)*a)) % 8 ∈ [6] := Adynatos.QuadraticIdentity.restrict 8
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.lit (2)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (3)) (.var 1))) (.lit (-1))) (.add (.add (.mul (.lit (1)) (.var 1)) (.lit (-2))) (.mul (.lit (-2)) (.var 0))) [6] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have mem3 : ((((1)*b)+(-2))+((-2)*a)) % 9 ∈ [2, 5, 8] := Adynatos.QuadraticIdentity.restrict 9
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.lit (2)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (3)) (.var 1))) (.lit (-1))) (.add (.add (.mul (.lit (1)) (.var 1)) (.lit (-2))) (.mul (.lit (-2)) (.var 0))) [2, 5, 8] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have grp2 : ((((1)*b)+(-2))+((-2)*a)) % 8 = 6 := by
    generalize ((((1)*b)+(-2))+((-2)*a)) % 8 = r at mem2 ⊢
    revert r; decide +kernel
  have grp3 : ((((1)*b)+(-2))+((-2)*a)) % 3 = 2 := by
    rw [← Int.emod_emod_of_dvd ((((1)*b)+(-2))+((-2)*a)) (by norm_num : (3:ℤ) ∣ 9)]
    generalize ((((1)*b)+(-2))+((-2)*a)) % 9 = r at mem3 ⊢
    revert r; decide +kernel
  obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 2 (by omega) iden
    (Adynatos.QuadraticIdentity.symbols 12 [5, 7] (by decide) (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
  exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
    (by norm_num)) hU hV
theorem AdynatosStep4 : ∀ a b : ℤ, ((1)*a*a*a*a + (1)*a*b + (1)*a + (1)*b*b*b + (1)*b + (3) : ℤ) = 0 → False := by
  intro a b eq
  have iden : ((((2)*b)+(-3))+((-4)*a)) * ((((((-26)+((-56)*a))+(((-32)*a)*a))+((-12)*b))+(((-16)*a)*b))+(((-8)*b)*b)) = (((-24)+((-16)*a))+(((-4)*a)*a)) ^ 2 + (-2) * ((15)+((8)*a)) ^ 2 := by
    linear_combination ((-16)) * eq
  have bez : (129 : ℤ) = (-16) * (((-24)+((-16)*a))+(((-4)*a)*a)) + ((-17)+((-8)*a)) * ((15)+((8)*a)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(-2)) p = -1 → (p : ℤ) ∣ ((((2)*b)+(-3))+((-4)*a)) →
      (p : ℤ) ∣ ((((((-26)+((-56)*a))+(((-32)*a)*a))+((-12)*b))+(((-16)*a)*b))+(((-8)*b)*b)) → (p : ℤ) ∣ (((-24)+((-16)*a))+(((-4)*a)*a)) → (p : ℤ) ∣ ((15)+((8)*a)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 129 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [3, 43] 1 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact Adynatos.QuadraticIdentity.exclude 3 (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (1)) (.var 1))) (.lit (3))) [(.add (.add (.lit (-24)) (.mul (.lit (-16)) (.var 0))) (.mul (.mul (.lit (-4)) (.var 0)) (.var 0))), (.add (.lit (15)) (.mul (.lit (8)) (.var 0)))] [(.add (.add (.mul (.lit (2)) (.var 1)) (.lit (-3))) (.mul (.lit (-4)) (.var 0))), (.add (.add (.add (.add (.add (.lit (-26)) (.mul (.lit (-56)) (.var 0))) (.mul (.mul (.lit (-32)) (.var 0)) (.var 0))) (.mul (.lit (-12)) (.var 1))) (.mul (.mul (.lit (-16)) (.var 0)) (.var 1))) (.mul (.mul (.lit (-8)) (.var 1)) (.var 1)))] a b
        (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
    · exact Adynatos.QuadraticIdentity.exclude 43 (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (1)) (.var 1))) (.lit (3))) [(.add (.add (.lit (-24)) (.mul (.lit (-16)) (.var 0))) (.mul (.mul (.lit (-4)) (.var 0)) (.var 0))), (.add (.lit (15)) (.mul (.lit (8)) (.var 0)))] [(.add (.add (.mul (.lit (2)) (.var 1)) (.lit (-3))) (.mul (.lit (-4)) (.var 0))), (.add (.add (.add (.add (.add (.lit (-26)) (.mul (.lit (-56)) (.var 0))) (.mul (.mul (.lit (-32)) (.var 0)) (.var 0))) (.mul (.lit (-12)) (.var 1))) (.mul (.mul (.lit (-16)) (.var 0)) (.var 1))) (.mul (.mul (.lit (-8)) (.var 1)) (.var 1)))] a b
        (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
  have mem2 : ((((2)*b)+(-3))+((-4)*a)) % 8 ∈ [3] := Adynatos.QuadraticIdentity.restrict 8
    (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (1)) (.var 1))) (.lit (3))) (.add (.add (.mul (.lit (2)) (.var 1)) (.lit (-3))) (.mul (.lit (-4)) (.var 0))) [3] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have grp2 : ((((2)*b)+(-3))+((-4)*a)) % 8 = 3 := by
    generalize ((((2)*b)+(-3))+((-4)*a)) % 8 = r at mem2 ⊢
    revert r; decide +kernel
  obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
    (Adynatos.QuadraticIdentity.symbols 8 [3, 5] (by decide) (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
  exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2] 8 (by norm_num) (by norm_num)
    (by norm_num)) hU hV
theorem AdynatosStep5 : ∀ a b : ℤ, ((1)*a*a*a*a + (2)*a*b + (1)*b*b*b + (-3) : ℤ) = 0 → False := by
  intro a b eq
  have iden : ((1)*b) * (((-2)*a)+(((-1)*b)*b)) = (((-1)*a)*a) ^ 2 + (-3) * (1) ^ 2 := by
    linear_combination ((-1)) * eq
  have bez : (1 : ℤ) = (0:ℤ) * (((-1)*a)*a) + (1) * (1) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(-3)) p = -1 → (p : ℤ) ∣ ((1)*b) →
      (p : ℤ) ∣ (((-2)*a)+(((-1)*b)*b)) → (p : ℤ) ∣ (((-1)*a)*a) → (p : ℤ) ∣ (1) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 1 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [] 0 (by norm_num) (by norm_num)
    simp only [List.not_mem_nil] at hl
  have mem2 : ((1)*b) % 4 ∈ [3] := Adynatos.QuadraticIdentity.restrict 4
    (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (2)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.lit (-3))) (.mul (.lit (1)) (.var 1)) [3] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have mem3 : ((1)*b) % 9 ∈ [1, 4, 7] := Adynatos.QuadraticIdentity.restrict 9
    (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (2)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.lit (-3))) (.mul (.lit (1)) (.var 1)) [1, 4, 7] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have grp2 : ((1)*b) % 4 = 3 := by
    generalize ((1)*b) % 4 = r at mem2 ⊢
    revert r; decide +kernel
  have grp3 : ((1)*b) % 3 = 1 := by
    rw [← Int.emod_emod_of_dvd ((1)*b) (by norm_num : (3:ℤ) ∣ 9)]
    generalize ((1)*b) % 9 = r at mem3 ⊢
    revert r; decide +kernel
  obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
    (Adynatos.QuadraticIdentity.symbols 12 [5, 7] (by decide) (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
  exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
    (by norm_num)) hU hV
theorem AdynatosStep6 : ∀ a b : ℤ, ((2)*a*a*a*a + (1)*a*b + (1)*a + (1)*b*b*b + (-2) : ℤ) = 0 → False := by
  intro a b eq
  have iden : (((((((1)*b)*b)+((1)*b))+(((1)*a)*b))+(1))+(((1)*a)*a)) * ((((((((((((((24)*a)*a)+(-4))+((-8)*a))+((((-4)*a)*a)*a))+(((((12)*a)*a)*a)*a))+(((-8)*a)*b))+((((((8)*a)*a)*a)*a)*a))+((((-4)*a)*a)*b))+((4)*b))+(((((-4)*a)*a)*a)*b))+((((((-8)*a)*a)*a)*a)*b))+((((12)*a)*b)*b)) = (((((-2)+((1)*a))+(((-7)*a)*a))+((((2)*a)*a)*a))+(((((4)*a)*a)*a)*a)) ^ 2 + (3) * ((((1)*a)+(((-1)*a)*a))+((((-4)*a)*a)*a)) ^ 2 := by
    linear_combination ((4) + (4)*a + (8)*a*a + (-4)*a*a*a + (-8)*a*a*a*a + (12)*a*b) * eq
  have bez : (282 : ℤ) = (((-141)+((-10)*a))+(((200)*a)*a)) * (((((-2)+((1)*a))+(((-7)*a)*a))+((((2)*a)*a)*a))+(((((4)*a)*a)*a)*a)) + ((((121)+((-456)*a))+(((40)*a)*a))+((((200)*a)*a)*a)) * ((((1)*a)+(((-1)*a)*a))+((((-4)*a)*a)*a)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(3)) p = -1 → (p : ℤ) ∣ (((((((1)*b)*b)+((1)*b))+(((1)*a)*b))+(1))+(((1)*a)*a)) →
      (p : ℤ) ∣ ((((((((((((((24)*a)*a)+(-4))+((-8)*a))+((((-4)*a)*a)*a))+(((((12)*a)*a)*a)*a))+(((-8)*a)*b))+((((((8)*a)*a)*a)*a)*a))+((((-4)*a)*a)*b))+((4)*b))+(((((-4)*a)*a)*a)*b))+((((((-8)*a)*a)*a)*a)*b))+((((12)*a)*b)*b)) → (p : ℤ) ∣ (((((-2)+((1)*a))+(((-7)*a)*a))+((((2)*a)*a)*a))+(((((4)*a)*a)*a)*a)) → (p : ℤ) ∣ ((((1)*a)+(((-1)*a)*a))+((((-4)*a)*a)*a)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 282 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 3, 47] 1 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · norm_num at hJ
    · norm_num at hJ
    · exact Adynatos.QuadraticIdentity.exclude 47 (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.lit (-2))) [(.add (.add (.add (.add (.lit (-2)) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.lit (-7)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (4)) (.var 0)) (.var 0)) (.var 0)) (.var 0))), (.add (.add (.mul (.lit (1)) (.var 0)) (.mul (.mul (.lit (-1)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (-4)) (.var 0)) (.var 0)) (.var 0)))] [(.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.lit (1))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.lit (24)) (.var 0)) (.var 0)) (.lit (-4))) (.mul (.lit (-8)) (.var 0))) (.mul (.mul (.mul (.lit (-4)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (12)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.lit (-8)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.mul (.mul (.lit (8)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (-4)) (.var 0)) (.var 0)) (.var 1))) (.mul (.lit (4)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-4)) (.var 0)) (.var 0)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.mul (.mul (.lit (-8)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (12)) (.var 0)) (.var 1)) (.var 1)))] a b
        (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
  have mem2 : (((((((1)*b)*b)+((1)*b))+(((1)*a)*b))+(1))+(((1)*a)*a)) % 4 ∈ [1, 3] := Adynatos.QuadraticIdentity.restrict 4
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.lit (-2))) (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.lit (1))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) [1, 3] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have mem3 : (((((((1)*b)*b)+((1)*b))+(((1)*a)*b))+(1))+(((1)*a)*a)) % 9 ∈ [2, 5, 8] := Adynatos.QuadraticIdentity.restrict 9
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.lit (-2))) (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.lit (1))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) [2, 5, 8] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have nonneg : 0 ≤ (((((((1)*b)*b)+((1)*b))+(((1)*a)*b))+(1))+(((1)*a)*a)) := by nlinarith [sq_nonneg (2*1*b + ((1) + (1)*a)), sq_nonneg (2*3*a + (-2))]
  have pos : 0 < (((((((1)*b)*b)+((1)*b))+(((1)*a)*b))+(1))+(((1)*a)*a)) := Adynatos.QuadraticIdentity.left_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) nonneg
  have grp2 : (((((((1)*b)*b)+((1)*b))+(((1)*a)*b))+(1))+(((1)*a)*a)) % 4 = 1 ∨ (((((((1)*b)*b)+((1)*b))+(((1)*a)*b))+(1))+(((1)*a)*a)) % 4 = 3 := by
    generalize (((((((1)*b)*b)+((1)*b))+(((1)*a)*b))+(1))+(((1)*a)*a)) % 4 = r at mem2 ⊢
    revert r; decide +kernel
  have grp3 : (((((((1)*b)*b)+((1)*b))+(((1)*a)*b))+(1))+(((1)*a)*a)) % 3 = 2 := by
    rw [← Int.emod_emod_of_dvd (((((((1)*b)*b)+((1)*b))+(((1)*a)*b))+(1))+(((1)*a)*a)) (by norm_num : (3:ℤ) ∣ 9)]
    generalize (((((((1)*b)*b)+((1)*b))+(((1)*a)*b))+(1))+(((1)*a)*a)) % 9 = r at mem3 ⊢
    revert r; decide +kernel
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
theorem AdynatosStep7 : ∀ a b : ℤ, ((-1)*a*a*a*a + (1)*a + (1)*b*b*b + (4)*b*b + (1) : ℤ) = 0 → False := by
  intro a b eq
  have iden : (((((((3)*b)*b)+((-1)*b))+(1))+((1)*a))+(((1)*a)*a)) * ((((((((((((378)+((405)*a))+(((1485)*a)*a))+((((54)*a)*a)*a))+(((((1080)*a)*a)*a)*a))+((1188)*b))+(((-216)*a)*b))+((((27)*a)*a)*b))+((((((243)*a)*a)*a)*a)*b))+(((270)*b)*b))+((((-81)*a)*b)*b))+(((((-81)*a)*a)*b)*b)) = ((((-18)+((-9)*a))+(((9)*a)*a))+(((((27)*a)*a)*a)*a)) ^ 2 + (3) * ((((-18)*a)+(((-9)*a)*a))+((((-24)*a)*a)*a)) ^ 2 := by
    linear_combination ((54) + (405)*a + (1134)*a*a + (729)*a*a*a*a + (810)*b + (-243)*a*b + (-243)*a*a*b) * eq
  have bez : (147384 : ℤ) = (((-8188)+((527)*a))+(((4776)*a)*a)) * ((((-18)+((-9)*a))+(((9)*a)*a))+(((((27)*a)*a)*a)*a)) + ((((3567)+((-10917)*a))+(((-1422)*a)*a))+((((5373)*a)*a)*a)) * ((((-18)*a)+(((-9)*a)*a))+((((-24)*a)*a)*a)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(3)) p = -1 → (p : ℤ) ∣ (((((((3)*b)*b)+((-1)*b))+(1))+((1)*a))+(((1)*a)*a)) →
      (p : ℤ) ∣ ((((((((((((378)+((405)*a))+(((1485)*a)*a))+((((54)*a)*a)*a))+(((((1080)*a)*a)*a)*a))+((1188)*b))+(((-216)*a)*b))+((((27)*a)*a)*b))+((((((243)*a)*a)*a)*a)*b))+(((270)*b)*b))+((((-81)*a)*b)*b))+(((((-81)*a)*a)*b)*b)) → (p : ℤ) ∣ ((((-18)+((-9)*a))+(((9)*a)*a))+(((((27)*a)*a)*a)*a)) → (p : ℤ) ∣ ((((-18)*a)+(((-9)*a)*a))+((((-24)*a)*a)*a)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 147384 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 3, 23, 89] 3 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · norm_num at hJ
    · norm_num at hJ
    · exact Adynatos.QuadraticIdentity.exclude 23 (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.mul (.lit (4)) (.var 1)) (.var 1))) (.lit (1))) [(.add (.add (.add (.lit (-18)) (.mul (.lit (-9)) (.var 0))) (.mul (.mul (.lit (9)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (27)) (.var 0)) (.var 0)) (.var 0)) (.var 0))), (.add (.add (.mul (.lit (-18)) (.var 0)) (.mul (.mul (.lit (-9)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (-24)) (.var 0)) (.var 0)) (.var 0)))] [(.add (.add (.add (.add (.mul (.mul (.lit (3)) (.var 1)) (.var 1)) (.mul (.lit (-1)) (.var 1))) (.lit (1))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.lit (378)) (.mul (.lit (405)) (.var 0))) (.mul (.mul (.lit (1485)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (54)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (1080)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (1188)) (.var 1))) (.mul (.mul (.lit (-216)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (27)) (.var 0)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.mul (.mul (.lit (243)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 1))) (.mul (.mul (.lit (270)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.lit (-81)) (.var 0)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-81)) (.var 0)) (.var 0)) (.var 1)) (.var 1)))] a b
        (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
    · exact Adynatos.QuadraticIdentity.exclude 89 (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.mul (.lit (4)) (.var 1)) (.var 1))) (.lit (1))) [(.add (.add (.add (.lit (-18)) (.mul (.lit (-9)) (.var 0))) (.mul (.mul (.lit (9)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (27)) (.var 0)) (.var 0)) (.var 0)) (.var 0))), (.add (.add (.mul (.lit (-18)) (.var 0)) (.mul (.mul (.lit (-9)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (-24)) (.var 0)) (.var 0)) (.var 0)))] [(.add (.add (.add (.add (.mul (.mul (.lit (3)) (.var 1)) (.var 1)) (.mul (.lit (-1)) (.var 1))) (.lit (1))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.lit (378)) (.mul (.lit (405)) (.var 0))) (.mul (.mul (.lit (1485)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (54)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (1080)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (1188)) (.var 1))) (.mul (.mul (.lit (-216)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (27)) (.var 0)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.mul (.mul (.lit (243)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 1))) (.mul (.mul (.lit (270)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.lit (-81)) (.var 0)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-81)) (.var 0)) (.var 0)) (.var 1)) (.var 1)))] a b
        (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
  have mem2 : (((((((3)*b)*b)+((-1)*b))+(1))+((1)*a))+(((1)*a)*a)) % 4 ∈ [1, 3] := Adynatos.QuadraticIdentity.restrict 4
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.mul (.lit (4)) (.var 1)) (.var 1))) (.lit (1))) (.add (.add (.add (.add (.mul (.mul (.lit (3)) (.var 1)) (.var 1)) (.mul (.lit (-1)) (.var 1))) (.lit (1))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) [1, 3] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have mem3 : (((((((3)*b)*b)+((-1)*b))+(1))+((1)*a))+(((1)*a)*a)) % 9 ∈ [6, 8] := Adynatos.QuadraticIdentity.restrict 9
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.mul (.lit (4)) (.var 1)) (.var 1))) (.lit (1))) (.add (.add (.add (.add (.mul (.mul (.lit (3)) (.var 1)) (.var 1)) (.mul (.lit (-1)) (.var 1))) (.lit (1))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) [6, 8] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have nonneg : 0 ≤ (((((((3)*b)*b)+((-1)*b))+(1))+((1)*a))+(((1)*a)*a)) := by nlinarith [sq_nonneg (2*3*b + ((-1))), sq_nonneg (2*12*a + (12))]
  have pos : 0 < (((((((3)*b)*b)+((-1)*b))+(1))+((1)*a))+(((1)*a)*a)) := Adynatos.QuadraticIdentity.left_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) nonneg
  have grp2 : (((((((3)*b)*b)+((-1)*b))+(1))+((1)*a))+(((1)*a)*a)) % 4 = 1 ∨ (((((((3)*b)*b)+((-1)*b))+(1))+((1)*a))+(((1)*a)*a)) % 4 = 3 := by
    generalize (((((((3)*b)*b)+((-1)*b))+(1))+((1)*a))+(((1)*a)*a)) % 4 = r at mem2 ⊢
    revert r; decide +kernel
  have grp3 : (((((((3)*b)*b)+((-1)*b))+(1))+((1)*a))+(((1)*a)*a)) % 3 = 2 ∨ (((((((3)*b)*b)+((-1)*b))+(1))+((1)*a))+(((1)*a)*a)) % 9 = 6 := by
    rw [← Int.emod_emod_of_dvd (((((((3)*b)*b)+((-1)*b))+(1))+((1)*a))+(((1)*a)*a)) (by norm_num : (3:ℤ) ∣ 9)]
    generalize (((((((3)*b)*b)+((-1)*b))+(1))+((1)*a))+(((1)*a)*a)) % 9 = r at mem3 ⊢
    revert r; decide +kernel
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
theorem AdynatosStep8 : ∀ a b : ℤ, ((2)*a*a*a*a + (1)*a*b + (1)*b*b*b + (2)*b + (1) : ℤ) = 0 → False := by
  intro a b eq
  have iden : (((((((1)*b)*b)+(((2)*a)*b))+(2))+((4)*a))+(((4)*a)*a)) * (((((((((((((17)*a)*a)+((2)*a))+((((28)*a)*a)*a))+(((((16)*a)*a)*a)*a))+((((((4)*a)*a)*a)*a)*a))+((((-8)*a)*a)*b))+((-1)*b))+(((-4)*a)*b))+(((((-8)*a)*a)*a)*b))+((((((-2)*a)*a)*a)*a)*b))+((((-3)*a)*b)*b)) = (((((6)*a)+(((10)*a)*a))+((((8)*a)*a)*a))+(((((2)*a)*a)*a)*a)) ^ 2 + (1) * ((((-1)+((-4)*a))+(((-2)*a)*a))+((((-2)*a)*a)*a)) ^ 2 := by
    linear_combination ((-1) + (-4)*a + (-14)*a*a + (-8)*a*a*a + (-2)*a*a*a*a + (-3)*a*b) * eq
  have bez : (173 : ℤ) = (((-172)+((-56)*a))+(((-98)*a)*a)) * (((((6)*a)+(((10)*a)*a))+((((8)*a)*a)*a))+(((((2)*a)*a)*a)*a)) + ((((-173)+((-340)*a))+(((-350)*a)*a))+((((-98)*a)*a)*a)) * ((((-1)+((-4)*a))+(((-2)*a)*a))+((((-2)*a)*a)*a)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(1)) p = -1 → (p : ℤ) ∣ (((((((1)*b)*b)+(((2)*a)*b))+(2))+((4)*a))+(((4)*a)*a)) →
      (p : ℤ) ∣ (((((((((((((17)*a)*a)+((2)*a))+((((28)*a)*a)*a))+(((((16)*a)*a)*a)*a))+((((((4)*a)*a)*a)*a)*a))+((((-8)*a)*a)*b))+((-1)*b))+(((-4)*a)*b))+(((((-8)*a)*a)*a)*b))+((((((-2)*a)*a)*a)*a)*b))+((((-3)*a)*b)*b)) → (p : ℤ) ∣ (((((6)*a)+(((10)*a)*a))+((((8)*a)*a)*a))+(((((2)*a)*a)*a)*a)) → (p : ℤ) ∣ ((((-1)+((-4)*a))+(((-2)*a)*a))+((((-2)*a)*a)*a)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 173 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [173] 1 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl
    · norm_num at hJ
  have mem2 : (((((((1)*b)*b)+(((2)*a)*b))+(2))+((4)*a))+(((4)*a)*a)) % 4 ∈ [3] := Adynatos.QuadraticIdentity.restrict 4
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (2)) (.var 1))) (.lit (1))) (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (2)) (.var 0)) (.var 1))) (.lit (2))) (.mul (.lit (4)) (.var 0))) (.mul (.mul (.lit (4)) (.var 0)) (.var 0))) [3] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have nonneg : 0 ≤ (((((((1)*b)*b)+(((2)*a)*b))+(2))+((4)*a))+(((4)*a)*a)) := by nlinarith [sq_nonneg (2*1*b + ((2)*a)), sq_nonneg (2*12*a + (16))]
  have pos : 0 < (((((((1)*b)*b)+(((2)*a)*b))+(2))+((4)*a))+(((4)*a)*a)) := Adynatos.QuadraticIdentity.left_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) nonneg
  have grp2 : (((((((1)*b)*b)+(((2)*a)*b))+(2))+((4)*a))+(((4)*a)*a)) % 4 = 3 := by
    generalize (((((((1)*b)*b)+(((2)*a)*b))+(2))+((4)*a))+(((4)*a)*a)) % 4 = r at mem2 ⊢
    revert r; decide +kernel
  obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
    (Adynatos.QuadraticIdentity.symbols 4 [3] (by decide) (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
  exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2] 8 (by norm_num) (by norm_num)
    (by norm_num)) hU hV
theorem AdynatosStep9 : ∀ a b : ℤ, ((2)*a*a*a*a + (1)*a*b + (1)*b*b*b + (-3) : ℤ) = 0 → False := by
  intro a b eq
  have first : ((((((1)*b)*b)+(((-2)*a)*b))+(3))+(((2)*a)*a)) % 32 ∈ [28] → False := by
    intro mem2
    have iden : ((((((1)*b)*b)+(((-2)*a)*b))+(3))+(((2)*a)*a)) * (((((((((((9)+(((13)*a)*a))+(((((4)*a)*a)*a)*a))+((((((-4)*a)*a)*a)*a)*a))+(((6)*a)*b))+(((((4)*a)*a)*a)*b))+((3)*b))+((((((-2)*a)*a)*a)*a)*b))+(((-3)*b)*b))+((((1)*a)*b)*b))+(((((2)*a)*a)*b)*b)) = (((((2)+((-3)*a))+(((-6)*a)*a))+((((-2)*a)*a)*a))+(((((2)*a)*a)*a)*a)) ^ 2 + (2) * ((((4)+((3)*a))+(((3)*a)*a))+((((-4)*a)*a)*a)) ^ 2 := by
      linear_combination ((3) + (12)*a + (-2)*a*a + (-2)*a*a*a*a + (-3)*b + (1)*a*b + (2)*a*a*b) * eq
    have bez : (24806 : ℤ) = (((3933)+((-4353)*a))+(((460)*a)*a)) * (((((2)+((-3)*a))+(((-6)*a)*a))+((((-2)*a)*a)*a))+(((((2)*a)*a)*a)*a)) + ((((4235)+((1950)*a))+(((-2234)*a)*a))+((((230)*a)*a)*a)) * ((((4)+((3)*a))+(((3)*a)*a))+((((-4)*a)*a)*a)) := by ring
    have last : ∀ p : ℕ, p.Prime → jacobiSym (-(2)) p = -1 → (p : ℤ) ∣ ((((((1)*b)*b)+(((-2)*a)*b))+(3))+(((2)*a)*a)) →
        (p : ℤ) ∣ (((((((((((9)+(((13)*a)*a))+(((((4)*a)*a)*a)*a))+((((((-4)*a)*a)*a)*a)*a))+(((6)*a)*b))+(((((4)*a)*a)*a)*b))+((3)*b))+((((((-2)*a)*a)*a)*a)*b))+(((-3)*b)*b))+((((1)*a)*b)*b))+(((((2)*a)*a)*b)*b)) → (p : ℤ) ∣ (((((2)+((-3)*a))+(((-6)*a)*a))+((((-2)*a)*a)*a))+(((((2)*a)*a)*a)*a)) → (p : ℤ) ∣ ((((4)+((3)*a))+(((3)*a)*a))+((((-4)*a)*a)*a)) → False := by
      intro p hp hJ hH hT hU hV
      have hN : (p : ℤ) ∣ 24806 := by
        rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
      have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 79, 157] 1 (by norm_num) (by norm_num)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · norm_num at hJ
      · exact Adynatos.QuadraticIdentity.exclude 79 (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.lit (-3))) [(.add (.add (.add (.add (.lit (2)) (.mul (.lit (-3)) (.var 0))) (.mul (.mul (.lit (-6)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (-2)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0)) (.var 0))), (.add (.add (.add (.lit (4)) (.mul (.lit (3)) (.var 0))) (.mul (.mul (.lit (3)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (-4)) (.var 0)) (.var 0)) (.var 0)))] [(.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (-2)) (.var 0)) (.var 1))) (.lit (3))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.lit (9)) (.mul (.mul (.lit (13)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (4)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.mul (.lit (-4)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.lit (6)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (4)) (.var 0)) (.var 0)) (.var 0)) (.var 1))) (.mul (.lit (3)) (.var 1))) (.mul (.mul (.mul (.mul (.mul (.lit (-2)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 1))) (.mul (.mul (.lit (-3)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 1)) (.var 1)))] a b
          (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
      · exact Adynatos.QuadraticIdentity.exclude 157 (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.lit (-3))) [(.add (.add (.add (.add (.lit (2)) (.mul (.lit (-3)) (.var 0))) (.mul (.mul (.lit (-6)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (-2)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0)) (.var 0))), (.add (.add (.add (.lit (4)) (.mul (.lit (3)) (.var 0))) (.mul (.mul (.lit (3)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (-4)) (.var 0)) (.var 0)) (.var 0)))] [(.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (-2)) (.var 0)) (.var 1))) (.lit (3))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.lit (9)) (.mul (.mul (.lit (13)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (4)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.mul (.lit (-4)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.lit (6)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (4)) (.var 0)) (.var 0)) (.var 0)) (.var 1))) (.mul (.lit (3)) (.var 1))) (.mul (.mul (.mul (.mul (.mul (.lit (-2)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 1))) (.mul (.mul (.lit (-3)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 1)) (.var 1)))] a b
          (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
    have nonneg : 0 ≤ ((((((1)*b)*b)+(((-2)*a)*b))+(3))+(((2)*a)*a)) := by nlinarith [sq_nonneg (2*1*b + ((-2)*a)), sq_nonneg (2*4*a + (0))]
    have pos : 0 < ((((((1)*b)*b)+(((-2)*a)*b))+(3))+(((2)*a)*a)) := Adynatos.QuadraticIdentity.left_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) nonneg
    have grp2 : ((((((1)*b)*b)+(((-2)*a)*b))+(3))+(((2)*a)*a)) % 32 = 28 := by
      generalize ((((((1)*b)*b)+(((-2)*a)*b))+(3))+(((2)*a)*a)) % 32 = r at mem2 ⊢
      revert r; decide +kernel
    obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 4 (by omega) iden
      (Adynatos.QuadraticIdentity.symbols 8 [7] (by decide) (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
  have second : (((((((1)*b)*b)+(((-2)*a)*b))+(7))+((-4)*a))+(((2)*a)*a)) % 32 ∈ [4] → False := by
    intro mem2
    have iden : (((((((1)*b)*b)+(((-2)*a)*b))+(7))+((-4)*a))+(((2)*a)*a)) * ((((((((((((((49)+((-64)*a))+(((53)*a)*a))+((((-16)*a)*a)*a))+(((((4)*a)*a)*a)*a))+((((((-4)*a)*a)*a)*a)*a))+(((14)*a)*b))+((((-8)*a)*a)*b))+(((((4)*a)*a)*a)*b))+((3)*b))+((((((-2)*a)*a)*a)*a)*b))+(((-7)*b)*b))+((((5)*a)*b)*b))+(((((2)*a)*a)*b)*b)) = (((((16)+((-19)*a))+(((8)*a)*a))+((((-2)*a)*a)*a))+(((((2)*a)*a)*a)*a)) ^ 2 + (6) * ((((4)+((1)*a))+(((1)*a)*a))+((((-2)*a)*a)*a)) ^ 2 := by
      linear_combination ((3) + (28)*a + (-18)*a*a + (-2)*a*a*a*a + (-7)*b + (5)*a*b + (2)*a*a*b) * eq
    have bez : (76436 : ℤ) = (((2867)+((2339)*a))+(((154)*a)*a)) * (((((16)+((-19)*a))+(((8)*a)*a))+((((-2)*a)*a)*a))+(((((2)*a)*a)*a)*a)) + ((((7641)+((2352)*a))+(((2262)*a)*a))+((((154)*a)*a)*a)) * ((((4)+((1)*a))+(((1)*a)*a))+((((-2)*a)*a)*a)) := by ring
    have last : ∀ p : ℕ, p.Prime → jacobiSym (-(6)) p = -1 → (p : ℤ) ∣ (((((((1)*b)*b)+(((-2)*a)*b))+(7))+((-4)*a))+(((2)*a)*a)) →
        (p : ℤ) ∣ ((((((((((((((49)+((-64)*a))+(((53)*a)*a))+((((-16)*a)*a)*a))+(((((4)*a)*a)*a)*a))+((((((-4)*a)*a)*a)*a)*a))+(((14)*a)*b))+((((-8)*a)*a)*b))+(((((4)*a)*a)*a)*b))+((3)*b))+((((((-2)*a)*a)*a)*a)*b))+(((-7)*b)*b))+((((5)*a)*b)*b))+(((((2)*a)*a)*b)*b)) → (p : ℤ) ∣ (((((16)+((-19)*a))+(((8)*a)*a))+((((-2)*a)*a)*a))+(((((2)*a)*a)*a)*a)) → (p : ℤ) ∣ ((((4)+((1)*a))+(((1)*a)*a))+((((-2)*a)*a)*a)) → False := by
      intro p hp hJ hH hT hU hV
      have hN : (p : ℤ) ∣ 76436 := by
        rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
      have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 97, 197] 2 (by norm_num) (by norm_num)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · norm_num at hJ
      · norm_num at hJ
      · norm_num at hJ
    have mem3 : (((((((1)*b)*b)+(((-2)*a)*b))+(7))+((-4)*a))+(((2)*a)*a)) % 9 ∈ [5] := Adynatos.QuadraticIdentity.restrict 9
      (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.lit (-3))) (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (-2)) (.var 0)) (.var 1))) (.lit (7))) (.mul (.lit (-4)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))) [5] [a, b] (by decide)
      (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
    have nonneg : 0 ≤ (((((((1)*b)*b)+(((-2)*a)*b))+(7))+((-4)*a))+(((2)*a)*a)) := by nlinarith [sq_nonneg (2*1*b + ((-2)*a)), sq_nonneg (2*4*a + (-16))]
    have pos : 0 < (((((((1)*b)*b)+(((-2)*a)*b))+(7))+((-4)*a))+(((2)*a)*a)) := Adynatos.QuadraticIdentity.left_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) nonneg
    have grp2 : (((((((1)*b)*b)+(((-2)*a)*b))+(7))+((-4)*a))+(((2)*a)*a)) % 32 = 4 := by
      generalize (((((((1)*b)*b)+(((-2)*a)*b))+(7))+((-4)*a))+(((2)*a)*a)) % 32 = r at mem2 ⊢
      revert r; decide +kernel
    have grp3 : (((((((1)*b)*b)+(((-2)*a)*b))+(7))+((-4)*a))+(((2)*a)*a)) % 3 = 2 := by
      rw [← Int.emod_emod_of_dvd (((((((1)*b)*b)+(((-2)*a)*b))+(7))+((-4)*a))+(((2)*a)*a)) (by norm_num : (3:ℤ) ∣ 9)]
      generalize (((((((1)*b)*b)+(((-2)*a)*b))+(7))+((-4)*a))+(((2)*a)*a)) % 9 = r at mem3 ⊢
      revert r; decide +kernel
    obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 4 (by omega) iden
      (Adynatos.QuadraticIdentity.symbols 24 [17] (by decide) (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
  exact (Adynatos.QuadraticIdentity.restrict_or 32 (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.lit (-3))) (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (-2)) (.var 0)) (.var 1))) (.lit (3))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))) (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (-2)) (.var 0)) (.var 1))) (.lit (7))) (.mul (.lit (-4)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0)))
    [28] [4] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq).elim first second
theorem AdynatosStep10 : ∀ a b : ℤ, ((1)*a*a*a*a + (6)*a + (1)*b*b*b + (1)*b + (1) : ℤ) = 0 → False := by
  intro a b eq
  have iden : (((1)*b)+((-2)*a)) * ((((-1)+(((-4)*a)*a))+(((-2)*a)*b))+(((-1)*b)*b)) = (((-1)+((-4)*a))+(((-1)*a)*a)) ^ 2 + (-2) * ((3)*a) ^ 2 := by
    linear_combination ((-1)) * eq
  have bez : (3 : ℤ) = (-3) * (((-1)+((-4)*a))+(((-1)*a)*a)) + ((-4)+((-1)*a)) * ((3)*a) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(-2)) p = -1 → (p : ℤ) ∣ (((1)*b)+((-2)*a)) →
      (p : ℤ) ∣ ((((-1)+(((-4)*a)*a))+(((-2)*a)*b))+(((-1)*b)*b)) → (p : ℤ) ∣ (((-1)+((-4)*a))+(((-1)*a)*a)) → (p : ℤ) ∣ ((3)*a) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 3 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [3] 1 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl
    · exact Adynatos.QuadraticIdentity.exclude 3 (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.lit (6)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (1)) (.var 1))) (.lit (1))) [(.add (.add (.lit (-1)) (.mul (.lit (-4)) (.var 0))) (.mul (.mul (.lit (-1)) (.var 0)) (.var 0))), (.mul (.lit (3)) (.var 0))] [(.add (.mul (.lit (1)) (.var 1)) (.mul (.lit (-2)) (.var 0))), (.add (.add (.add (.lit (-1)) (.mul (.mul (.lit (-4)) (.var 0)) (.var 0))) (.mul (.mul (.lit (-2)) (.var 0)) (.var 1))) (.mul (.mul (.lit (-1)) (.var 1)) (.var 1)))] a b
        (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
  have mem2 : (((1)*b)+((-2)*a)) % 16 ∈ [6] := Adynatos.QuadraticIdentity.restrict 16
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.lit (6)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (1)) (.var 1))) (.lit (1))) (.add (.mul (.lit (1)) (.var 1)) (.mul (.lit (-2)) (.var 0))) [6] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have grp2 : (((1)*b)+((-2)*a)) % 16 = 6 := by
    generalize (((1)*b)+((-2)*a)) % 16 = r at mem2 ⊢
    revert r; decide +kernel
  obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 2 (by omega) iden
    (Adynatos.QuadraticIdentity.symbols 8 [3, 5] (by decide) (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
  exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2] 8 (by norm_num) (by norm_num)
    (by norm_num)) hU hV
theorem AdynatosStep11 : ∀ a b : ℤ, ((1)*a*a*a*a + (4)*a + (1)*b*b*b + (-1)*b*b + (1) : ℤ) = 0 → False := by
  intro a b eq
  have iden : (((1)*b)+(1)) * (((-2)+((2)*b))+(((-1)*b)*b)) = ((-1)+(((-1)*a)*a)) ^ 2 + (-2) * ((-1)+((1)*a)) ^ 2 := by
    linear_combination ((-1)) * eq
  have bez : (2 : ℤ) = (-1) * ((-1)+(((-1)*a)*a)) + ((-1)+((-1)*a)) * ((-1)+((1)*a)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(-2)) p = -1 → (p : ℤ) ∣ (((1)*b)+(1)) →
      (p : ℤ) ∣ (((-2)+((2)*b))+(((-1)*b)*b)) → (p : ℤ) ∣ ((-1)+(((-1)*a)*a)) → (p : ℤ) ∣ ((-1)+((1)*a)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 2 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2] 1 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl
    · norm_num at hJ
  have mem2 : (((1)*b)+(1)) % 32 ∈ [12, 20] := Adynatos.QuadraticIdentity.restrict 32
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.lit (4)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.mul (.lit (-1)) (.var 1)) (.var 1))) (.lit (1))) (.add (.mul (.lit (1)) (.var 1)) (.lit (1))) [12, 20] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have grp2 : (((1)*b)+(1)) % 32 = 12 ∨ (((1)*b)+(1)) % 32 = 20 := by
    generalize (((1)*b)+(1)) % 32 = r at mem2 ⊢
    revert r; decide +kernel
  rcases grp2 with g2 | g2
  · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 4 (by omega) iden
      (Adynatos.QuadraticIdentity.symbols 8 [3, 5] (by decide) (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
  · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 4 (by omega) iden
      (Adynatos.QuadraticIdentity.symbols 8 [3, 5] (by decide) (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
