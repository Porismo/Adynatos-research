import Jump
import QuadraticIdentity
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem AdynatosStep0 : ∀ a b : ℤ, ((1)*a*a*a*a + (1)*a*b + (1)*a + (1)*b*b*b + (1)*b + (-3) : ℤ) = 0 → False := by
  intro a b eq
  have iden : ((((1)*b)+(-1))+(((-1)*a)*a)) * (((((((-8)+((-4)*a))+(((-8)*a)*a))+(((((-4)*a)*a)*a)*a))+((-4)*b))+((((-4)*a)*a)*b))+(((-4)*b)*b)) = (((-1)+((-4)*a))+((((-2)*a)*a)*a)) ^ 2 + (-5) * (1) ^ 2 := by
    linear_combination ((-4)) * eq
  have bez : (1 : ℤ) = (0:ℤ) * (((-1)+((-4)*a))+((((-2)*a)*a)*a)) + (1) * (1) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(-5)) p = -1 → (p : ℤ) ∣ ((((1)*b)+(-1))+(((-1)*a)*a)) →
      (p : ℤ) ∣ (((((((-8)+((-4)*a))+(((-8)*a)*a))+(((((-4)*a)*a)*a)*a))+((-4)*b))+((((-4)*a)*a)*b))+(((-4)*b)*b)) → (p : ℤ) ∣ (((-1)+((-4)*a))+((((-2)*a)*a)*a)) → (p : ℤ) ∣ (1) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 1 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [] 0 (by norm_num) (by norm_num)
    simp only [List.not_mem_nil] at hl
  have mem2 : ((((1)*b)+(-1))+(((-1)*a)*a)) % 4 ∈ [1] := Adynatos.QuadraticIdentity.restrict 4
    (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (1)) (.var 1))) (.lit (-3))) (.add (.add (.mul (.lit (1)) (.var 1)) (.lit (-1))) (.mul (.mul (.lit (-1)) (.var 0)) (.var 0))) [1] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have mem5 : ((((1)*b)+(-1))+(((-1)*a)*a)) % 25 ∈ [3, 8, 10, 13, 15, 18, 23] := Adynatos.QuadraticIdentity.restrict 25
    (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (1)) (.var 1))) (.lit (-3))) (.add (.add (.mul (.lit (1)) (.var 1)) (.lit (-1))) (.mul (.mul (.lit (-1)) (.var 0)) (.var 0))) [3, 8, 10, 13, 15, 18, 23] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have grp2 : ((((1)*b)+(-1))+(((-1)*a)*a)) % 4 = 1 := by
    generalize ((((1)*b)+(-1))+(((-1)*a)*a)) % 4 = r at mem2 ⊢
    revert r; decide +kernel
  have grp5 : ((((1)*b)+(-1))+(((-1)*a)*a)) % 5 = 3 ∨ ((((1)*b)+(-1))+(((-1)*a)*a)) % 25 = 10 ∨ ((((1)*b)+(-1))+(((-1)*a)*a)) % 25 = 15 := by
    rw [← Int.emod_emod_of_dvd ((((1)*b)+(-1))+(((-1)*a)*a)) (by norm_num : (5:ℤ) ∣ 25)]
    generalize ((((1)*b)+(-1))+(((-1)*a)*a)) % 25 = r at mem5 ⊢
    revert r; decide +kernel
  rcases grp5 with g5 | g5 | g5
  · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
      (Adynatos.QuadraticIdentity.symbols 20 [7, 13] (by decide) (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 5] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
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
theorem AdynatosStep1 : ∀ a b : ℤ, ((1)*a*a*a*a + (-1)*a*b + (1)*a + (-1)*b*b*b + (1)*b + (3) : ℤ) = 0 → False := by
  intro a b eq
  have iden : ((((6)*b)+(-9))+(((2)*a)*a)) * (((((((90)+((72)*a))+(((-72)*a)*a))+(((((8)*a)*a)*a)*a))+((108)*b))+((((-24)*a)*a)*b))+(((72)*b)*b)) = (((-18)+((18)*a))+((((4)*a)*a)*a)) ^ 2 + (2) * (((-9)+((-12)*a))+(((-6)*a)*a)) ^ 2 := by
    linear_combination ((-432)) * eq
  have bez : (2322 : ℤ) = ((-93)+((-42)*a)) * (((-18)+((18)*a))+((((4)*a)*a)*a)) + (((-72)+((-6)*a))+(((-28)*a)*a)) * (((-9)+((-12)*a))+(((-6)*a)*a)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(2)) p = -1 → (p : ℤ) ∣ ((((6)*b)+(-9))+(((2)*a)*a)) →
      (p : ℤ) ∣ (((((((90)+((72)*a))+(((-72)*a)*a))+(((((8)*a)*a)*a)*a))+((108)*b))+((((-24)*a)*a)*b))+(((72)*b)*b)) → (p : ℤ) ∣ (((-18)+((18)*a))+((((4)*a)*a)*a)) → (p : ℤ) ∣ (((-9)+((-12)*a))+(((-6)*a)*a)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 2322 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 3, 43] 3 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · norm_num at hJ
    · norm_num at hJ
    · norm_num at hJ
  have mem2 : ((((6)*b)+(-9))+(((2)*a)*a)) % 8 ∈ [7] := Adynatos.QuadraticIdentity.restrict 8
    (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (-1)) (.var 0)) (.var 1))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.mul (.lit (-1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (1)) (.var 1))) (.lit (3))) (.add (.add (.mul (.lit (6)) (.var 1)) (.lit (-9))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))) [7] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have hT : 0 ≤ (((((((90)+((72)*a))+(((-72)*a)*a))+(((((8)*a)*a)*a)*a))+((108)*b))+((((-24)*a)*a)*b))+(((72)*b)*b)) := by
    rcases (show a ≤ -4 ∨ 2 ≤ a ∨ a = -3 ∨ a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 by omega) with h | h | h | h | h | h | h
    · have hG : 0 ≤ (3564) + (5184)*a + (-3888)*a*a + (432)*a*a*a*a := by
        obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ a = (-4) - u :=
          ⟨(-4) - a, by omega, by omega⟩
        have e : 0 ≤ ((31212) + (74304)*u + (37584)*u^2 + (6912)*u^3 + (432)*u^4) := by positivity
        exact e.trans_eq (by ring)
      nlinarith [sq_nonneg (2*36*b + ((54) + (-12)*a*a)), hG]
    · have hG : 0 ≤ (3564) + (5184)*a + (-3888)*a*a + (432)*a*a*a*a := by
        obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ a = (2) + u :=
          ⟨a - (2), by omega, by omega⟩
        have e : 0 ≤ ((5292) + (3456)*u + (6480)*u^2 + (3456)*u^3 + (432)*u^4) := by positivity
        exact e.trans_eq (by ring)
      nlinarith [sq_nonneg (2*36*b + ((54) + (-12)*a*a)), hG]
    · exact (Adynatos.QuadraticIdentity.off_fibre 5 (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (-1)) (.var 0)) (.var 1))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.mul (.lit (-1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (1)) (.var 1))) (.lit (3))) (-3) a b (by decide) (by decide +kernel) h eq).elim
    · exact (Adynatos.QuadraticIdentity.off_fibre 2 (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (-1)) (.var 0)) (.var 1))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.mul (.lit (-1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (1)) (.var 1))) (.lit (3))) (-2) a b (by decide) (by decide +kernel) h eq).elim
    · exact (Adynatos.QuadraticIdentity.off_fibre 5 (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (-1)) (.var 0)) (.var 1))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.mul (.lit (-1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (1)) (.var 1))) (.lit (3))) (-1) a b (by decide) (by decide +kernel) h eq).elim
    · exact (Adynatos.QuadraticIdentity.off_fibre 2 (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (-1)) (.var 0)) (.var 1))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.mul (.lit (-1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (1)) (.var 1))) (.lit (3))) (0) a b (by decide) (by decide +kernel) h eq).elim
    · exact (Adynatos.QuadraticIdentity.off_fibre 7 (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (-1)) (.var 0)) (.var 1))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.mul (.lit (-1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (1)) (.var 1))) (.lit (3))) (1) a b (by decide) (by decide +kernel) h eq).elim
  have pos : 0 < ((((6)*b)+(-9))+(((2)*a)*a)) := Adynatos.QuadraticIdentity.right_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) hT
  have grp2 : ((((6)*b)+(-9))+(((2)*a)*a)) % 8 = 7 := by
    generalize ((((6)*b)+(-9))+(((2)*a)*a)) % 8 = r at mem2 ⊢
    revert r; decide +kernel
  obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
    (Adynatos.QuadraticIdentity.symbols 8 [7] (by decide) (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
  exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2] 8 (by norm_num) (by norm_num)
    (by norm_num)) hU hV
theorem AdynatosStep2 : ∀ a b : ℤ, ((1)*a*a*a*a + (1)*a*b + (1)*a + (1)*b*b*b + (-1)*b + (3) : ℤ) = 0 → False := by
  intro a b eq
  exact AdynatosStep1 ((1)*a) ((-1)*b) (by linear_combination (1) * eq)
theorem AdynatosStep3 : ∀ a b : ℤ, ((1)*a*a*a*a + (1)*a + (-1)*b*b*b + (2)*b*b + (1) : ℤ) = 0 → False := by
  intro a b eq
  have iden : (((2)*b)+((1)*a)) * ((((((128)*a)+(((32)*a)*a))+((-256)*b))+(((-64)*a)*b))+(((128)*b)*b)) = (((2)+((1)*a))+(((16)*a)*a)) ^ 2 + (7) * ((-6)+((-3)*a)) ^ 2 := by
    linear_combination ((-256)) * eq
  have bez : (192 : ℤ) = (3) * (((2)+((1)*a))+(((16)*a)*a)) + ((-31)+((16)*a)) * ((-6)+((-3)*a)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(7)) p = -1 → (p : ℤ) ∣ (((2)*b)+((1)*a)) →
      (p : ℤ) ∣ ((((((128)*a)+(((32)*a)*a))+((-256)*b))+(((-64)*a)*b))+(((128)*b)*b)) → (p : ℤ) ∣ (((2)+((1)*a))+(((16)*a)*a)) → (p : ℤ) ∣ ((-6)+((-3)*a)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 192 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 3] 6 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · norm_num at hJ
    · exact Adynatos.QuadraticIdentity.exclude 3 (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.mul (.lit (-1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.mul (.lit (2)) (.var 1)) (.var 1))) (.lit (1))) [(.add (.add (.lit (2)) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.lit (16)) (.var 0)) (.var 0))), (.add (.lit (-6)) (.mul (.lit (-3)) (.var 0)))] [(.add (.mul (.lit (2)) (.var 1)) (.mul (.lit (1)) (.var 0))), (.add (.add (.add (.add (.mul (.lit (128)) (.var 0)) (.mul (.mul (.lit (32)) (.var 0)) (.var 0))) (.mul (.lit (-256)) (.var 1))) (.mul (.mul (.lit (-64)) (.var 0)) (.var 1))) (.mul (.mul (.lit (128)) (.var 1)) (.var 1)))] a b
        (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
  have mem7 : (((2)*b)+((1)*a)) % 7 ∈ [3, 5] := Adynatos.QuadraticIdentity.restrict 7
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.mul (.lit (-1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.mul (.lit (2)) (.var 1)) (.var 1))) (.lit (1))) (.add (.mul (.lit (2)) (.var 1)) (.mul (.lit (1)) (.var 0))) [3, 5] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have hT : 0 ≤ ((((((128)*a)+(((32)*a)*a))+((-256)*b))+(((-64)*a)*b))+(((128)*b)*b)) := by
    rcases (show a ≤ -4 ∨ 2 ≤ a ∨ a = -3 ∨ a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 by omega) with h | h | h | h | h | h | h
    · have hG : 0 ≤ (-64) + (32)*a + (12)*a*a := by
        obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ a = (-4) - u :=
          ⟨(-4) - a, by omega, by omega⟩
        have e : 0 ≤ ((64)*u + (12)*u^2) := by positivity
        exact e.trans_eq (by ring)
      nlinarith [sq_nonneg (2*4*b + ((-8) + (-2)*a)), hG]
    · have hG : 0 ≤ (-64) + (32)*a + (12)*a*a := by
        obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ a = (2) + u :=
          ⟨a - (2), by omega, by omega⟩
        have e : 0 ≤ ((48) + (80)*u + (12)*u^2) := by positivity
        exact e.trans_eq (by ring)
      nlinarith [sq_nonneg (2*4*b + ((-8) + (-2)*a)), hG]
    · exact (Adynatos.QuadraticIdentity.off_fibre 3 (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.mul (.lit (-1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.mul (.lit (2)) (.var 1)) (.var 1))) (.lit (1))) (-3) a b (by decide) (by decide +kernel) h eq).elim
    · exact (Adynatos.QuadraticIdentity.off_fibre 7 (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.mul (.lit (-1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.mul (.lit (2)) (.var 1)) (.var 1))) (.lit (1))) (-2) a b (by decide) (by decide +kernel) h eq).elim
    · exact (Adynatos.QuadraticIdentity.off_fibre 3 (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.mul (.lit (-1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.mul (.lit (2)) (.var 1)) (.var 1))) (.lit (1))) (-1) a b (by decide) (by decide +kernel) h eq).elim
    · exact (Adynatos.QuadraticIdentity.off_fibre 3 (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.mul (.lit (-1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.mul (.lit (2)) (.var 1)) (.var 1))) (.lit (1))) (0) a b (by decide) (by decide +kernel) h eq).elim
    · exact (Adynatos.QuadraticIdentity.off_fibre 5 (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.mul (.lit (-1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.mul (.lit (2)) (.var 1)) (.var 1))) (.lit (1))) (1) a b (by decide) (by decide +kernel) h eq).elim
  have pos : 0 < (((2)*b)+((1)*a)) := Adynatos.QuadraticIdentity.right_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) hT
  have grp7 : (((2)*b)+((1)*a)) % 7 = 3 ∨ (((2)*b)+((1)*a)) % 7 = 5 := by
    generalize (((2)*b)+((1)*a)) % 7 = r at mem7 ⊢
    revert r; decide +kernel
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
theorem AdynatosStep4 : ∀ a b : ℤ, ((1)*a*a*a*a + (1)*a + (1)*b*b*b + (2)*b*b + (1) : ℤ) = 0 → False := by
  intro a b eq
  exact AdynatosStep3 ((1)*a) ((-1)*b) (by linear_combination (1) * eq)
theorem AdynatosStep5 : ∀ a b : ℤ, ((1)*a*a*a*a + (1)*a*b + (1)*a + (1)*b*b*b + (-5) : ℤ) = 0 → False := by
  intro a b eq
  have iden : ((((2)*b)+(1))+(((1)*a)*a)) * (((((((1)+((4)*a))+(((2)*a)*a))+(((((1)*a)*a)*a)*a))+((-2)*b))+((((-2)*a)*a)*b))+(((4)*b)*b)) = (((4)+((-3)*a))+((((1)*a)*a)*a)) ^ 2 + (1) * (((-5)+((-2)*a))+(((1)*a)*a)) ^ 2 := by
    linear_combination ((8)) * eq
  have bez : (92 : ℤ) = ((13)+((-3)*a)) * (((4)+((-3)*a))+((((1)*a)*a)*a)) + (((-8)+((-7)*a))+(((3)*a)*a)) * (((-5)+((-2)*a))+(((1)*a)*a)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(1)) p = -1 → (p : ℤ) ∣ ((((2)*b)+(1))+(((1)*a)*a)) →
      (p : ℤ) ∣ (((((((1)+((4)*a))+(((2)*a)*a))+(((((1)*a)*a)*a)*a))+((-2)*b))+((((-2)*a)*a)*b))+(((4)*b)*b)) → (p : ℤ) ∣ (((4)+((-3)*a))+((((1)*a)*a)*a)) → (p : ℤ) ∣ (((-5)+((-2)*a))+(((1)*a)*a)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 92 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 23] 2 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · norm_num at hJ
    · exact Adynatos.QuadraticIdentity.exclude 23 (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.lit (-5))) [(.add (.add (.lit (4)) (.mul (.lit (-3)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0))), (.add (.add (.lit (-5)) (.mul (.lit (-2)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0)))] [(.add (.add (.mul (.lit (2)) (.var 1)) (.lit (1))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.lit (1)) (.mul (.lit (4)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-2)) (.var 1))) (.mul (.mul (.mul (.lit (-2)) (.var 0)) (.var 0)) (.var 1))) (.mul (.mul (.lit (4)) (.var 1)) (.var 1)))] a b
        (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
  have mem2 : ((((2)*b)+(1))+(((1)*a)*a)) % 4 ∈ [3] := Adynatos.QuadraticIdentity.restrict 4
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.lit (-5))) (.add (.add (.mul (.lit (2)) (.var 1)) (.lit (1))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) [3] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have hT : 0 ≤ (((((((1)+((4)*a))+(((2)*a)*a))+(((((1)*a)*a)*a)*a))+((-2)*b))+((((-2)*a)*a)*b))+(((4)*b)*b)) := by
    rcases (show a ≤ -2 ∨ 0 ≤ a ∨ a = -1 by omega) with h | h | h
    · have hG : 0 ≤ (12) + (64)*a + (24)*a*a + (12)*a*a*a*a := by
        obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ a = (-2) - u :=
          ⟨(-2) - a, by omega, by omega⟩
        have e : 0 ≤ ((172) + (416)*u + (312)*u^2 + (96)*u^3 + (12)*u^4) := by positivity
        exact e.trans_eq (by ring)
      nlinarith [sq_nonneg (2*4*b + ((-2) + (-2)*a*a)), hG]
    · have hG : 0 ≤ (12) + (64)*a + (24)*a*a + (12)*a*a*a*a := by
        obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ a = (0) + u :=
          ⟨a - (0), by omega, by omega⟩
        have e : 0 ≤ ((12) + (64)*u + (24)*u^2 + (12)*u^4) := by positivity
        exact e.trans_eq (by ring)
      nlinarith [sq_nonneg (2*4*b + ((-2) + (-2)*a*a)), hG]
    · exact (Adynatos.QuadraticIdentity.off_fibre 2 (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.lit (-5))) (-1) a b (by decide) (by decide +kernel) h eq).elim
  have pos : 0 < ((((2)*b)+(1))+(((1)*a)*a)) := Adynatos.QuadraticIdentity.right_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) hT
  have grp2 : ((((2)*b)+(1))+(((1)*a)*a)) % 4 = 3 := by
    generalize ((((2)*b)+(1))+(((1)*a)*a)) % 4 = r at mem2 ⊢
    revert r; decide +kernel
  obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
    (Adynatos.QuadraticIdentity.symbols 4 [3] (by decide) (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
  exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2] 8 (by norm_num) (by norm_num)
    (by norm_num)) hU hV
theorem AdynatosStep6 : ∀ a b : ℤ, ((1)*a*a*a*a + (1)*a*b + (-1)*a + (1)*b*b*b + (5) : ℤ) = 0 → False := by
  intro a b eq
  have first : ((((((1)*b)*b)+(2))+((1)*a))+(((2)*a)*a)) % 64 ∈ [1, 7, 9, 15, 17, 23, 25, 31, 33, 39, 41, 47, 49, 55, 57, 63] → False := by
    intro mem2
    have iden : ((((((1)*b)*b)+(2))+((1)*a))+(((2)*a)*a)) * ((((((((4)+(((8)*a)*a))+(((((4)*a)*a)*a)*a))+((-5)*b))+(((1)*a)*b))+((((((-1)*a)*a)*a)*a)*b))+(((-2)*b)*b))+(((((-2)*a)*a)*b)*b)) = ((((-3)+((1)*a))+(((4)*a)*a))+(((((1)*a)*a)*a)*a)) ^ 2 + (6) * ((-2)+(((-2)*a)*a)) ^ 2 := by
      linear_combination ((-5) + (1)*a + (-1)*a*a*a*a + (-2)*b + (-2)*a*a*b) * eq
    have bez : (74 : ℤ) = ((-12)+((-2)*a)) * ((((-3)+((1)*a))+(((4)*a)*a))+(((((1)*a)*a)*a)*a)) + ((((-19)+((-3)*a))+(((-6)*a)*a))+((((-1)*a)*a)*a)) * ((-2)+(((-2)*a)*a)) := by ring
    have last : ∀ p : ℕ, p.Prime → jacobiSym (-(6)) p = -1 → (p : ℤ) ∣ ((((((1)*b)*b)+(2))+((1)*a))+(((2)*a)*a)) →
        (p : ℤ) ∣ ((((((((4)+(((8)*a)*a))+(((((4)*a)*a)*a)*a))+((-5)*b))+(((1)*a)*b))+((((((-1)*a)*a)*a)*a)*b))+(((-2)*b)*b))+(((((-2)*a)*a)*b)*b)) → (p : ℤ) ∣ ((((-3)+((1)*a))+(((4)*a)*a))+(((((1)*a)*a)*a)*a)) → (p : ℤ) ∣ ((-2)+(((-2)*a)*a)) → False := by
      intro p hp hJ hH hT hU hV
      have hN : (p : ℤ) ∣ 74 := by
        rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
      have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 37] 1 (by norm_num) (by norm_num)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · norm_num at hJ
      · exact Adynatos.QuadraticIdentity.exclude 37 (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.lit (-1)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.lit (5))) [(.add (.add (.add (.lit (-3)) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.lit (4)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))), (.add (.lit (-2)) (.mul (.mul (.lit (-2)) (.var 0)) (.var 0)))] [(.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.lit (2))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.add (.lit (4)) (.mul (.mul (.lit (8)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (4)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-5)) (.var 1))) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 1))) (.mul (.mul (.lit (-2)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-2)) (.var 0)) (.var 0)) (.var 1)) (.var 1)))] a b
          (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
    have mem3 : ((((((1)*b)*b)+(2))+((1)*a))+(((2)*a)*a)) % 9 ∈ [3] := Adynatos.QuadraticIdentity.restrict 9
      (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.lit (-1)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.lit (5))) (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.lit (2))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))) [3] [a, b] (by decide)
      (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
    have nonneg : 0 ≤ ((((((1)*b)*b)+(2))+((1)*a))+(((2)*a)*a)) := by nlinarith [sq_nonneg (2*1*b + (0)), sq_nonneg (2*8*a + (4))]
    have pos : 0 < ((((((1)*b)*b)+(2))+((1)*a))+(((2)*a)*a)) := Adynatos.QuadraticIdentity.left_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) nonneg
    have grp2 : ((((((1)*b)*b)+(2))+((1)*a))+(((2)*a)*a)) % 8 = 1 ∨ ((((((1)*b)*b)+(2))+((1)*a))+(((2)*a)*a)) % 8 = 7 := by
      rw [← Int.emod_emod_of_dvd ((((((1)*b)*b)+(2))+((1)*a))+(((2)*a)*a)) (by norm_num : (8:ℤ) ∣ 64)]
      generalize ((((((1)*b)*b)+(2))+((1)*a))+(((2)*a)*a)) % 64 = r at mem2 ⊢
      revert r; decide +kernel
    have grp3 : ((((((1)*b)*b)+(2))+((1)*a))+(((2)*a)*a)) % 9 = 3 := by
      generalize ((((((1)*b)*b)+(2))+((1)*a))+(((2)*a)*a)) % 9 = r at mem3 ⊢
      revert r; decide +kernel
    rcases grp2 with g2 | g2
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 3 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 24 [19] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 3 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 24 [13] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
  have second : ((((((((1)*b)*b)+((1)*b))+(((2)*a)*b))+(4))+((4)*a))+(((3)*a)*a)) % 64 ∈ [4, 36, 48] → False := by
    intro mem2
    have iden : ((((((((1)*b)*b)+((1)*b))+(((2)*a)*b))+(4))+((4)*a))+(((3)*a)*a)) * ((((((((((((((84)+((136)*a))+(((140)*a)*a))+((((88)*a)*a)*a))+(((((40)*a)*a)*a)*a))+((-36)*b))+(((-44)*a)*b))+((((-44)*a)*a)*b))+((((((8)*a)*a)*a)*a)*a))+(((((-24)*a)*a)*a)*b))+((((((-4)*a)*a)*a)*a)*b))+(((-12)*b)*b))+((((4)*a)*b)*b))+(((((4)*a)*a)*b)*b)) = (((((-12)+((9)*a))+(((18)*a)*a))+((((10)*a)*a)*a))+(((((2)*a)*a)*a)*a)) ^ 2 + (3) * ((((12)+((19)*a))+(((10)*a)*a))+((((2)*a)*a)*a)) ^ 2 := by
      linear_combination ((-48) + (-64)*a + (-32)*a*a + (-16)*a*a*a + (-4)*a*a*a*a + (-12)*b + (4)*a*b + (4)*a*a*b) * eq
    have bez : (2928 : ℤ) = (((-229)+((98)*a))+(((34)*a)*a)) * (((((-12)+((9)*a))+(((18)*a)*a))+((((10)*a)*a)*a))+(((((2)*a)*a)*a)*a)) + ((((15)+((246)*a))+(((-98)*a)*a))+((((-34)*a)*a)*a)) * ((((12)+((19)*a))+(((10)*a)*a))+((((2)*a)*a)*a)) := by ring
    have last : ∀ p : ℕ, p.Prime → jacobiSym (-(3)) p = -1 → (p : ℤ) ∣ ((((((((1)*b)*b)+((1)*b))+(((2)*a)*b))+(4))+((4)*a))+(((3)*a)*a)) →
        (p : ℤ) ∣ ((((((((((((((84)+((136)*a))+(((140)*a)*a))+((((88)*a)*a)*a))+(((((40)*a)*a)*a)*a))+((-36)*b))+(((-44)*a)*b))+((((-44)*a)*a)*b))+((((((8)*a)*a)*a)*a)*a))+(((((-24)*a)*a)*a)*b))+((((((-4)*a)*a)*a)*a)*b))+(((-12)*b)*b))+((((4)*a)*b)*b))+(((((4)*a)*a)*b)*b)) → (p : ℤ) ∣ (((((-12)+((9)*a))+(((18)*a)*a))+((((10)*a)*a)*a))+(((((2)*a)*a)*a)*a)) → (p : ℤ) ∣ ((((12)+((19)*a))+(((10)*a)*a))+((((2)*a)*a)*a)) → False := by
      intro p hp hJ hH hT hU hV
      have hN : (p : ℤ) ∣ 2928 := by
        rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
      have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 3, 61] 4 (by norm_num) (by norm_num)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · norm_num at hJ
      · norm_num at hJ
      · norm_num at hJ
    have mem3 : ((((((((1)*b)*b)+((1)*b))+(((2)*a)*b))+(4))+((4)*a))+(((3)*a)*a)) % 9 ∈ [6] := Adynatos.QuadraticIdentity.restrict 9
      (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.lit (-1)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.lit (5))) (.add (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.lit (2)) (.var 0)) (.var 1))) (.lit (4))) (.mul (.lit (4)) (.var 0))) (.mul (.mul (.lit (3)) (.var 0)) (.var 0))) [6] [a, b] (by decide)
      (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
    have nonneg : 0 ≤ ((((((((1)*b)*b)+((1)*b))+(((2)*a)*b))+(4))+((4)*a))+(((3)*a)*a)) := by nlinarith [sq_nonneg (2*1*b + ((1) + (2)*a)), sq_nonneg (2*8*a + (12))]
    have pos : 0 < ((((((((1)*b)*b)+((1)*b))+(((2)*a)*b))+(4))+((4)*a))+(((3)*a)*a)) := Adynatos.QuadraticIdentity.left_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) nonneg
    have grp2 : ((((((((1)*b)*b)+((1)*b))+(((2)*a)*b))+(4))+((4)*a))+(((3)*a)*a)) % 16 = 4 ∨ ((((((((1)*b)*b)+((1)*b))+(((2)*a)*b))+(4))+((4)*a))+(((3)*a)*a)) % 64 = 48 := by
      rw [← Int.emod_emod_of_dvd ((((((((1)*b)*b)+((1)*b))+(((2)*a)*b))+(4))+((4)*a))+(((3)*a)*a)) (by norm_num : (16:ℤ) ∣ 64)]
      generalize ((((((((1)*b)*b)+((1)*b))+(((2)*a)*b))+(4))+((4)*a))+(((3)*a)*a)) % 64 = r at mem2 ⊢
      revert r; decide +kernel
    have grp3 : ((((((((1)*b)*b)+((1)*b))+(((2)*a)*b))+(4))+((4)*a))+(((3)*a)*a)) % 9 = 6 := by
      generalize ((((((((1)*b)*b)+((1)*b))+(((2)*a)*b))+(4))+((4)*a))+(((3)*a)*a)) % 9 = r at mem3 ⊢
      revert r; decide +kernel
    rcases grp2 with g2 | g2
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 12 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 12 [11] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 48 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 12 [5] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
  exact (Adynatos.QuadraticIdentity.restrict_or 64 (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.lit (-1)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.lit (5))) (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.lit (2))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))) (.add (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.lit (2)) (.var 0)) (.var 1))) (.lit (4))) (.mul (.lit (4)) (.var 0))) (.mul (.mul (.lit (3)) (.var 0)) (.var 0)))
    [1, 7, 9, 15, 17, 23, 25, 31, 33, 39, 41, 47, 49, 55, 57, 63] [4, 36, 48] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq).elim first second
theorem AdynatosStep7 : ∀ a b : ℤ, ((1)*a*a*a*a + (1)*a*b + (1)*b*b*b + (-1)*b*b + (3) : ℤ) = 0 → False := by
  intro a b eq
  have first : (((((((1)*b)*b)+((-2)*b))+(3))+((1)*a))+(((1)*a)*a)) % 3 ∈ [2] → False := by
    intro mem3
    have iden : (((((((1)*b)*b)+((-2)*b))+(3))+((1)*a))+(((1)*a)*a)) * (((((((((12)+(((20)*a)*a))+((4)*a))+((4)*b))+((((8)*a)*a)*b))+(((4)*a)*b))+((((((-4)*a)*a)*a)*a)*b))+(((-4)*b)*b))+(((((-4)*a)*a)*b)*b)) = ((((-3)+((-1)*a))+(((-3)*a)*a))+(((((2)*a)*a)*a)*a)) ^ 2 + (3) * (((-1)+((-1)*a))+(((-3)*a)*a)) ^ 2 := by
      linear_combination ((8) + (4)*a + (12)*a*a + (-4)*a*a*a*a + (-4)*b + (-4)*a*a*b) * eq
    have bez : (30 : ℤ) = ((-16)+((-3)*a)) * ((((-3)+((-1)*a))+(((-3)*a)*a))+(((((2)*a)*a)*a)*a)) + ((((18)+((7)*a))+(((-10)*a)*a))+((((-2)*a)*a)*a)) * (((-1)+((-1)*a))+(((-3)*a)*a)) := by ring
    have last : ∀ p : ℕ, p.Prime → jacobiSym (-(3)) p = -1 → (p : ℤ) ∣ (((((((1)*b)*b)+((-2)*b))+(3))+((1)*a))+(((1)*a)*a)) →
        (p : ℤ) ∣ (((((((((12)+(((20)*a)*a))+((4)*a))+((4)*b))+((((8)*a)*a)*b))+(((4)*a)*b))+((((((-4)*a)*a)*a)*a)*b))+(((-4)*b)*b))+(((((-4)*a)*a)*b)*b)) → (p : ℤ) ∣ ((((-3)+((-1)*a))+(((-3)*a)*a))+(((((2)*a)*a)*a)*a)) → (p : ℤ) ∣ (((-1)+((-1)*a))+(((-3)*a)*a)) → False := by
      intro p hp hJ hH hT hU hV
      have hN : (p : ℤ) ∣ 30 := by
        rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
      have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 3, 5] 1 (by norm_num) (by norm_num)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · norm_num at hJ
      · norm_num at hJ
      · exact Adynatos.QuadraticIdentity.exclude 5 (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.mul (.lit (-1)) (.var 1)) (.var 1))) (.lit (3))) [(.add (.add (.add (.lit (-3)) (.mul (.lit (-1)) (.var 0))) (.mul (.mul (.lit (-3)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0)) (.var 0))), (.add (.add (.lit (-1)) (.mul (.lit (-1)) (.var 0))) (.mul (.mul (.lit (-3)) (.var 0)) (.var 0)))] [(.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (-2)) (.var 1))) (.lit (3))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.add (.add (.lit (12)) (.mul (.mul (.lit (20)) (.var 0)) (.var 0))) (.mul (.lit (4)) (.var 0))) (.mul (.lit (4)) (.var 1))) (.mul (.mul (.mul (.lit (8)) (.var 0)) (.var 0)) (.var 1))) (.mul (.mul (.lit (4)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.mul (.mul (.lit (-4)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 1))) (.mul (.mul (.lit (-4)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-4)) (.var 0)) (.var 0)) (.var 1)) (.var 1)))] a b
          (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
    have mem2 : (((((((1)*b)*b)+((-2)*b))+(3))+((1)*a))+(((1)*a)*a)) % 4 ∈ [1, 3] := Adynatos.QuadraticIdentity.restrict 4
      (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.mul (.lit (-1)) (.var 1)) (.var 1))) (.lit (3))) (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (-2)) (.var 1))) (.lit (3))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) [1, 3] [a, b] (by decide)
      (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
    have nonneg : 0 ≤ (((((((1)*b)*b)+((-2)*b))+(3))+((1)*a))+(((1)*a)*a)) := by nlinarith [sq_nonneg (2*1*b + ((-2))), sq_nonneg (2*4*a + (4))]
    have pos : 0 < (((((((1)*b)*b)+((-2)*b))+(3))+((1)*a))+(((1)*a)*a)) := Adynatos.QuadraticIdentity.left_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) nonneg
    have grp2 : (((((((1)*b)*b)+((-2)*b))+(3))+((1)*a))+(((1)*a)*a)) % 4 = 1 ∨ (((((((1)*b)*b)+((-2)*b))+(3))+((1)*a))+(((1)*a)*a)) % 4 = 3 := by
      generalize (((((((1)*b)*b)+((-2)*b))+(3))+((1)*a))+(((1)*a)*a)) % 4 = r at mem2 ⊢
      revert r; decide +kernel
    have grp3 : (((((((1)*b)*b)+((-2)*b))+(3))+((1)*a))+(((1)*a)*a)) % 3 = 2 := by
      generalize (((((((1)*b)*b)+((-2)*b))+(3))+((1)*a))+(((1)*a)*a)) % 3 = r at mem3 ⊢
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
  have second : (((((((1)*b)*b)+(((1)*a)*b))+(5))+((-2)*a))+(((2)*a)*a)) % 3 ∈ [2] → False := by
    intro mem3
    have iden : (((((((1)*b)*b)+(((1)*a)*b))+(5))+((-2)*a))+(((2)*a)*a)) * ((((((((((((((132)+((-96)*a))+(((120)*a)*a))+((((-36)*a)*a)*a))+(((((20)*a)*a)*a)*a))+((-12)*b))+(((-28)*a)*b))+((((4)*a)*a)*b))+((((((4)*a)*a)*a)*a)*a))+(((((-8)*a)*a)*a)*b))+((((((-4)*a)*a)*a)*a)*b))+(((-20)*b)*b))+((((16)*a)*b)*b))+(((((-4)*a)*a)*b)*b)) = (((((18)+((6)*a))+(((-3)*a)*a))+((((5)*a)*a)*a))+(((((2)*a)*a)*a)*a)) ^ 2 + (3) * ((((12)+((-12)*a))+(((9)*a)*a))+((((-1)*a)*a)*a)) ^ 2 := by
      linear_combination ((-32) + (-32)*a + (16)*a*a + (-12)*a*a*a + (-4)*a*a*a*a + (-20)*b + (16)*a*b + (-4)*a*a*b) * eq
    have bez : (29796 : ℤ) = (((2602)+((110)*a))+(((-59)*a)*a)) * (((((18)+((6)*a))+(((-3)*a)*a))+((((5)*a)*a)*a))+(((((2)*a)*a)*a)*a)) + ((((-1420)+((-2886)*a))+(((-1137)*a)*a))+((((-118)*a)*a)*a)) * ((((12)+((-12)*a))+(((9)*a)*a))+((((-1)*a)*a)*a)) := by ring
    have last : ∀ p : ℕ, p.Prime → jacobiSym (-(3)) p = -1 → (p : ℤ) ∣ (((((((1)*b)*b)+(((1)*a)*b))+(5))+((-2)*a))+(((2)*a)*a)) →
        (p : ℤ) ∣ ((((((((((((((132)+((-96)*a))+(((120)*a)*a))+((((-36)*a)*a)*a))+(((((20)*a)*a)*a)*a))+((-12)*b))+(((-28)*a)*b))+((((4)*a)*a)*b))+((((((4)*a)*a)*a)*a)*a))+(((((-8)*a)*a)*a)*b))+((((((-4)*a)*a)*a)*a)*b))+(((-20)*b)*b))+((((16)*a)*b)*b))+(((((-4)*a)*a)*b)*b)) → (p : ℤ) ∣ (((((18)+((6)*a))+(((-3)*a)*a))+((((5)*a)*a)*a))+(((((2)*a)*a)*a)*a)) → (p : ℤ) ∣ ((((12)+((-12)*a))+(((9)*a)*a))+((((-1)*a)*a)*a)) → False := by
      intro p hp hJ hH hT hU hV
      have hN : (p : ℤ) ∣ 29796 := by
        rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
      have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 3, 13, 191] 2 (by norm_num) (by norm_num)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl
      · norm_num at hJ
      · norm_num at hJ
      · norm_num at hJ
      · exact Adynatos.QuadraticIdentity.exclude 191 (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.mul (.lit (-1)) (.var 1)) (.var 1))) (.lit (3))) [(.add (.add (.add (.add (.lit (18)) (.mul (.lit (6)) (.var 0))) (.mul (.mul (.lit (-3)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (5)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0)) (.var 0))), (.add (.add (.add (.lit (12)) (.mul (.lit (-12)) (.var 0))) (.mul (.mul (.lit (9)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)))] [(.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.lit (5))) (.mul (.lit (-2)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.lit (132)) (.mul (.lit (-96)) (.var 0))) (.mul (.mul (.lit (120)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (-36)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (20)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-12)) (.var 1))) (.mul (.mul (.lit (-28)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (4)) (.var 0)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.mul (.mul (.lit (4)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-8)) (.var 0)) (.var 0)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.mul (.mul (.lit (-4)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 1))) (.mul (.mul (.lit (-20)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.lit (16)) (.var 0)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-4)) (.var 0)) (.var 0)) (.var 1)) (.var 1)))] a b
          (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
    have mem2 : (((((((1)*b)*b)+(((1)*a)*b))+(5))+((-2)*a))+(((2)*a)*a)) % 4 ∈ [1] := Adynatos.QuadraticIdentity.restrict 4
      (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.mul (.lit (-1)) (.var 1)) (.var 1))) (.lit (3))) (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.lit (5))) (.mul (.lit (-2)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))) [1] [a, b] (by decide)
      (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
    have nonneg : 0 ≤ (((((((1)*b)*b)+(((1)*a)*b))+(5))+((-2)*a))+(((2)*a)*a)) := by nlinarith [sq_nonneg (2*1*b + ((1)*a)), sq_nonneg (2*7*a + (-8))]
    have pos : 0 < (((((((1)*b)*b)+(((1)*a)*b))+(5))+((-2)*a))+(((2)*a)*a)) := Adynatos.QuadraticIdentity.left_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) nonneg
    have grp2 : (((((((1)*b)*b)+(((1)*a)*b))+(5))+((-2)*a))+(((2)*a)*a)) % 4 = 1 := by
      generalize (((((((1)*b)*b)+(((1)*a)*b))+(5))+((-2)*a))+(((2)*a)*a)) % 4 = r at mem2 ⊢
      revert r; decide +kernel
    have grp3 : (((((((1)*b)*b)+(((1)*a)*b))+(5))+((-2)*a))+(((2)*a)*a)) % 3 = 2 := by
      generalize (((((((1)*b)*b)+(((1)*a)*b))+(5))+((-2)*a))+(((2)*a)*a)) % 3 = r at mem3 ⊢
      revert r; decide +kernel
    obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
      (Adynatos.QuadraticIdentity.symbols 12 [5] (by decide) (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
  exact (Adynatos.QuadraticIdentity.restrict_or 3 (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.mul (.lit (-1)) (.var 1)) (.var 1))) (.lit (3))) (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (-2)) (.var 1))) (.lit (3))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.lit (5))) (.mul (.lit (-2)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0)))
    [2] [2] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq).elim first second
theorem AdynatosStep8 : ∀ a b : ℤ, ((1)*a*a*a*a + (2)*a + (-1)*b*b*b + (-1)*b + (5) : ℤ) = 0 → False := by
  intro a b eq
  have iden : (((((1)*b)+(1))+((2)*a))+(((1)*a)*a)) * (((((((((8)+((16)*a))+(((24)*a)*a))+((((16)*a)*a)*a))+(((((4)*a)*a)*a)*a))+((-4)*b))+(((-8)*a)*b))+((((-4)*a)*a)*b))+(((4)*b)*b)) = ((((-1)+((7)*a))+(((6)*a)*a))+((((2)*a)*a)*a)) ^ 2 + (3) * ((-3)+((-3)*a)) ^ 2 := by
    linear_combination ((-4)) * eq
  have bez : (12 : ℤ) = (-3) * ((((-1)+((7)*a))+(((6)*a)*a))+((((2)*a)*a)*a)) + (((-3)+((-4)*a))+(((-2)*a)*a)) * ((-3)+((-3)*a)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(3)) p = -1 → (p : ℤ) ∣ (((((1)*b)+(1))+((2)*a))+(((1)*a)*a)) →
      (p : ℤ) ∣ (((((((((8)+((16)*a))+(((24)*a)*a))+((((16)*a)*a)*a))+(((((4)*a)*a)*a)*a))+((-4)*b))+(((-8)*a)*b))+((((-4)*a)*a)*b))+(((4)*b)*b)) → (p : ℤ) ∣ ((((-1)+((7)*a))+(((6)*a)*a))+((((2)*a)*a)*a)) → (p : ℤ) ∣ ((-3)+((-3)*a)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 12 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 3] 2 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · norm_num at hJ
    · norm_num at hJ
  have mem2 : (((((1)*b)+(1))+((2)*a))+(((1)*a)*a)) % 16 ∈ [4, 12] := Adynatos.QuadraticIdentity.restrict 16
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.lit (2)) (.var 0))) (.mul (.mul (.mul (.lit (-1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (-1)) (.var 1))) (.lit (5))) (.add (.add (.add (.mul (.lit (1)) (.var 1)) (.lit (1))) (.mul (.lit (2)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) [4, 12] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have mem3 : (((((1)*b)+(1))+((2)*a))+(((1)*a)*a)) % 3 ∈ [2] := Adynatos.QuadraticIdentity.restrict 3
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.lit (2)) (.var 0))) (.mul (.mul (.mul (.lit (-1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (-1)) (.var 1))) (.lit (5))) (.add (.add (.add (.mul (.lit (1)) (.var 1)) (.lit (1))) (.mul (.lit (2)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) [2] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have hT : 0 ≤ (((((((((8)+((16)*a))+(((24)*a)*a))+((((16)*a)*a)*a))+(((((4)*a)*a)*a)*a))+((-4)*b))+(((-8)*a)*b))+((((-4)*a)*a)*b))+(((4)*b)*b)) := by
    rcases (show a ≤ -1 ∨ -1 ≤ a by omega) with h | h
    · have hG : 0 ≤ (7) + (12)*a + (18)*a*a + (12)*a*a*a + (3)*a*a*a*a := by
        obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ a = (-1) - u :=
          ⟨(-1) - a, by omega, by omega⟩
        have e : 0 ≤ ((4) + (3)*u^4) := by positivity
        exact e.trans_eq (by ring)
      nlinarith [sq_nonneg (2*1*b + ((-1) + (-2)*a + (-1)*a*a)), hG]
    · have hG : 0 ≤ (7) + (12)*a + (18)*a*a + (12)*a*a*a + (3)*a*a*a*a := by
        obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ a = (-1) + u :=
          ⟨a - (-1), by omega, by omega⟩
        have e : 0 ≤ ((4) + (3)*u^4) := by positivity
        exact e.trans_eq (by ring)
      nlinarith [sq_nonneg (2*1*b + ((-1) + (-2)*a + (-1)*a*a)), hG]
  have pos : 0 < (((((1)*b)+(1))+((2)*a))+(((1)*a)*a)) := Adynatos.QuadraticIdentity.right_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) hT
  have grp2 : (((((1)*b)+(1))+((2)*a))+(((1)*a)*a)) % 16 = 4 ∨ (((((1)*b)+(1))+((2)*a))+(((1)*a)*a)) % 16 = 12 := by
    generalize (((((1)*b)+(1))+((2)*a))+(((1)*a)*a)) % 16 = r at mem2 ⊢
    revert r; decide +kernel
  have grp3 : (((((1)*b)+(1))+((2)*a))+(((1)*a)*a)) % 3 = 2 := by
    generalize (((((1)*b)+(1))+((2)*a))+(((1)*a)*a)) % 3 = r at mem3 ⊢
    revert r; decide +kernel
  rcases grp2 with g2 | g2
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
theorem AdynatosStep9 : ∀ a b : ℤ, ((1)*a*a*a*a + (2)*a + (1)*b*b*b + (1)*b + (5) : ℤ) = 0 → False := by
  intro a b eq
  exact AdynatosStep8 ((1)*a) ((-1)*b) (by linear_combination (1) * eq)
theorem AdynatosStep10 : ∀ a b : ℤ, ((1)*a*a*a*a + (1)*a*a + (1)*a*b + (1)*b*b*b + (-1)*b + (1) : ℤ) = 0 → False := by
  intro a b eq
  have iden : (((1)*b)+((-1)*a)) * (((((4)+((-4)*a))+(((-4)*a)*a))+(((-4)*a)*b))+(((-4)*b)*b)) = (((-3)+((-1)*a))+(((-2)*a)*a)) ^ 2 + (-5) * ((1)+((1)*a)) ^ 2 := by
    linear_combination ((-4)) * eq
  have bez : (4 : ℤ) = (-1) * (((-3)+((-1)*a))+(((-2)*a)*a)) + ((1)+((-2)*a)) * ((1)+((1)*a)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(-5)) p = -1 → (p : ℤ) ∣ (((1)*b)+((-1)*a)) →
      (p : ℤ) ∣ (((((4)+((-4)*a))+(((-4)*a)*a))+(((-4)*a)*b))+(((-4)*b)*b)) → (p : ℤ) ∣ (((-3)+((-1)*a))+(((-2)*a)*a)) → (p : ℤ) ∣ ((1)+((1)*a)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 4 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2] 2 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl
    · norm_num at hJ
  have mem2 : (((1)*b)+((-1)*a)) % 16 ∈ [4, 12] := Adynatos.QuadraticIdentity.restrict 16
    (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (-1)) (.var 1))) (.lit (1))) (.add (.mul (.lit (1)) (.var 1)) (.mul (.lit (-1)) (.var 0))) [4, 12] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have mem5 : (((1)*b)+((-1)*a)) % 5 ∈ [2, 3] := Adynatos.QuadraticIdentity.restrict 5
    (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (-1)) (.var 1))) (.lit (1))) (.add (.mul (.lit (1)) (.var 1)) (.mul (.lit (-1)) (.var 0))) [2, 3] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have grp2 : (((1)*b)+((-1)*a)) % 16 = 4 ∨ (((1)*b)+((-1)*a)) % 16 = 12 := by
    generalize (((1)*b)+((-1)*a)) % 16 = r at mem2 ⊢
    revert r; decide +kernel
  have grp5 : (((1)*b)+((-1)*a)) % 5 = 2 ∨ (((1)*b)+((-1)*a)) % 5 = 3 := by
    generalize (((1)*b)+((-1)*a)) % 5 = r at mem5 ⊢
    revert r; decide +kernel
  rcases grp2 with g2 | g2
  · rcases grp5 with g5 | g5
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 4 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 20 [7, 13] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 5] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 4 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 20 [3, 17] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 5] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
  · rcases grp5 with g5 | g5
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 4 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 20 [3, 17] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 5] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 4 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 20 [7, 13] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 5] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
theorem AdynatosStep11 : ∀ a b : ℤ, ((4)*a*a*a*a + (1)*a*b + (1)*b*b*b + (-1)*b + (-1) : ℤ) = 0 → False := by
  intro a b eq
  have iden : ((((1)*b)*b)+(((2)*a)*a)) * ((((((((((1)+((-2)*a))+(((5)*a)*a))+((((-4)*a)*a)*a))+(((((4)*a)*a)*a)*a))+((1)*b))+((((((-4)*a)*a)*a)*a)*b))+(((-1)*b)*b))+((((1)*a)*b)*b))+(((((-2)*a)*a)*b)*b)) = ((((-2)*a)+(((-1)*a)*a))+(((((4)*a)*a)*a)*a)) ^ 2 + (1) * (((1)+(((-1)*a)*a))+((((-4)*a)*a)*a)) ^ 2 := by
    linear_combination ((1) + (-4)*a*a*a*a + (-1)*b + (1)*a*b + (-2)*a*a*b) * eq
  have bez : (7 : ℤ) = (((9)+((-6)*a))+(((-40)*a)*a)) * ((((-2)*a)+(((-1)*a)*a))+(((((4)*a)*a)*a)*a)) + ((((7)+((18)*a))+(((4)*a)*a))+((((-40)*a)*a)*a)) * (((1)+(((-1)*a)*a))+((((-4)*a)*a)*a)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(1)) p = -1 → (p : ℤ) ∣ ((((1)*b)*b)+(((2)*a)*a)) →
      (p : ℤ) ∣ ((((((((((1)+((-2)*a))+(((5)*a)*a))+((((-4)*a)*a)*a))+(((((4)*a)*a)*a)*a))+((1)*b))+((((((-4)*a)*a)*a)*a)*b))+(((-1)*b)*b))+((((1)*a)*b)*b))+(((((-2)*a)*a)*b)*b)) → (p : ℤ) ∣ ((((-2)*a)+(((-1)*a)*a))+(((((4)*a)*a)*a)*a)) → (p : ℤ) ∣ (((1)+(((-1)*a)*a))+((((-4)*a)*a)*a)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 7 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [7] 1 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl
    · exact Adynatos.QuadraticIdentity.exclude 7 (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (4)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (-1)) (.var 1))) (.lit (-1))) [(.add (.add (.mul (.lit (-2)) (.var 0)) (.mul (.mul (.lit (-1)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (4)) (.var 0)) (.var 0)) (.var 0)) (.var 0))), (.add (.add (.lit (1)) (.mul (.mul (.lit (-1)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (-4)) (.var 0)) (.var 0)) (.var 0)))] [(.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.add (.add (.add (.lit (1)) (.mul (.lit (-2)) (.var 0))) (.mul (.mul (.lit (5)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (-4)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (4)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (1)) (.var 1))) (.mul (.mul (.mul (.mul (.mul (.lit (-4)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 1))) (.mul (.mul (.lit (-1)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-2)) (.var 0)) (.var 0)) (.var 1)) (.var 1)))] a b
        (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
  have mem2 : ((((1)*b)*b)+(((2)*a)*a)) % 4 ∈ [3] := Adynatos.QuadraticIdentity.restrict 4
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (4)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (-1)) (.var 1))) (.lit (-1))) (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))) [3] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have nonneg : 0 ≤ ((((1)*b)*b)+(((2)*a)*a)) := by nlinarith [sq_nonneg (2*1*b + (0)), sq_nonneg (2*8*a + (0))]
  have pos : 0 < ((((1)*b)*b)+(((2)*a)*a)) := Adynatos.QuadraticIdentity.left_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) nonneg
  have grp2 : ((((1)*b)*b)+(((2)*a)*a)) % 4 = 3 := by
    generalize ((((1)*b)*b)+(((2)*a)*a)) % 4 = r at mem2 ⊢
    revert r; decide +kernel
  obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
    (Adynatos.QuadraticIdentity.symbols 4 [3] (by decide) (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
  exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2] 8 (by norm_num) (by norm_num)
    (by norm_num)) hU hV
theorem AdynatosStep12 : ∀ a b : ℤ, ((1)*a*a*a*a + (-2)*a*b + (1)*a + (-1)*b*b*b + (2) : ℤ) = 0 → False := by
  intro a b eq
  have iden : (((1)*b)+(1)) * ((((4)+((8)*a))+((-4)*b))+(((4)*b)*b)) = ((-3)+(((2)*a)*a)) ^ 2 + (3) * ((-1)+((-2)*a)) ^ 2 := by
    linear_combination ((-4)) * eq
  have bez : (5 : ℤ) = (-2) * ((-3)+(((2)*a)*a)) + ((1)+((-2)*a)) * ((-1)+((-2)*a)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(3)) p = -1 → (p : ℤ) ∣ (((1)*b)+(1)) →
      (p : ℤ) ∣ ((((4)+((8)*a))+((-4)*b))+(((4)*b)*b)) → (p : ℤ) ∣ ((-3)+(((2)*a)*a)) → (p : ℤ) ∣ ((-1)+((-2)*a)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 5 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [5] 1 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl
    · exact Adynatos.QuadraticIdentity.exclude 5 (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (-2)) (.var 0)) (.var 1))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.mul (.lit (-1)) (.var 1)) (.var 1)) (.var 1))) (.lit (2))) [(.add (.lit (-3)) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))), (.add (.lit (-1)) (.mul (.lit (-2)) (.var 0)))] [(.add (.mul (.lit (1)) (.var 1)) (.lit (1))), (.add (.add (.add (.lit (4)) (.mul (.lit (8)) (.var 0))) (.mul (.lit (-4)) (.var 1))) (.mul (.mul (.lit (4)) (.var 1)) (.var 1)))] a b
        (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
  have mem2 : (((1)*b)+(1)) % 4 ∈ [1, 3] := Adynatos.QuadraticIdentity.restrict 4
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (-2)) (.var 0)) (.var 1))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.mul (.lit (-1)) (.var 1)) (.var 1)) (.var 1))) (.lit (2))) (.add (.mul (.lit (1)) (.var 1)) (.lit (1))) [1, 3] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have mem3 : (((1)*b)+(1)) % 9 ∈ [2, 5, 8] := Adynatos.QuadraticIdentity.restrict 9
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (-2)) (.var 0)) (.var 1))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.mul (.lit (-1)) (.var 1)) (.var 1)) (.var 1))) (.lit (2))) (.add (.mul (.lit (1)) (.var 1)) (.lit (1))) [2, 5, 8] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have region : 0 ≤ (3) + (8)*a ∨ 0 < (108) + (108)*a + (27)*a*a + (32)*a*a*a + (108)*a*a*a*a + (54)*a*a*a*a*a + (27)*a*a*a*a*a*a*a*a := by
    rcases (show a ≤ -1 ∨ 0 ≤ a by omega) with h | h
    · right
      obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ a = (-1) - u :=
        ⟨(-1) - a, by omega, by omega⟩
      have e : 0 < ((76) + (228)*u + (795)*u^2 + (1372)*u^3 + (1728)*u^4 + (1458)*u^5 + (756)*u^6 + (216)*u^7 + (27)*u^8) := by positivity
      exact e.trans_eq (by ring)
    · right
      obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ a = (0) + u :=
        ⟨a - (0), by omega, by omega⟩
      have e : 0 < ((108) + (108)*u + (27)*u^2 + (32)*u^3 + (108)*u^4 + (54)*u^5 + (27)*u^8) := by positivity
      exact e.trans_eq (by ring)
  have key : ((2)*a + (3)*b*b) ^ 2 * ((8)*a + (3)*b*b) = (108) + (108)*a + (27)*a*a + (32)*a*a*a + (108)*a*a*a*a + (54)*a*a*a*a*a + (27)*a*a*a*a*a*a*a*a := by
    linear_combination ((-54) + (-27)*a + (-27)*a*a*a*a + (-54)*a*b + (-27)*b*b*b) * eq
  have hT : 0 ≤ ((((4)+((8)*a))+((-4)*b))+(((4)*b)*b)) := by
    rcases region with hG | hD
    · linarith only [sq_nonneg (2*1*b + ((-1))), hG]
    · linarith only [sq_nonneg (1*b + ((-2))), Adynatos.QuadraticIdentity.disc_nonneg key hD]
  have pos : 0 < (((1)*b)+(1)) := Adynatos.QuadraticIdentity.right_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) hT
  have grp2 : (((1)*b)+(1)) % 4 = 1 ∨ (((1)*b)+(1)) % 4 = 3 := by
    generalize (((1)*b)+(1)) % 4 = r at mem2 ⊢
    revert r; decide +kernel
  have grp3 : (((1)*b)+(1)) % 3 = 2 := by
    rw [← Int.emod_emod_of_dvd (((1)*b)+(1)) (by norm_num : (3:ℤ) ∣ 9)]
    generalize (((1)*b)+(1)) % 9 = r at mem3 ⊢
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
theorem AdynatosStep13 : ∀ a b : ℤ, ((1)*a*a*a*a + (2)*a*b + (1)*a + (1)*b*b*b + (2) : ℤ) = 0 → False := by
  intro a b eq
  exact AdynatosStep12 ((1)*a) ((-1)*b) (by linear_combination (1) * eq)
theorem AdynatosStep14 : ∀ a b : ℤ, ((2)*a*a*a*a + (1)*a*b + (1)*a + (1)*b*b*b + (1)*b + (1) : ℤ) = 0 → False := by
  intro a b eq
  have iden : ((((((1)*b)*b)+((-3)*b))+(4))+(((1)*a)*a)) * (((((((((((60)+(((28)*a)*a))+((((-8)*a)*a)*a))+(((((-20)*a)*a)*a)*a))+((44)*b))+(((-4)*a)*b))+((((12)*a)*a)*b))+((((((-8)*a)*a)*a)*a)*b))+(((24)*b)*b))+((((4)*a)*b)*b))+(((((-4)*a)*a)*b)*b)) = ((((16)+((-5)*a))+(((-22)*a)*a))+(((((4)*a)*a)*a)*a)) ^ 2 + (3) * ((((2)+((17)*a))+(((-2)*a)*a))+((((-6)*a)*a)*a)) ^ 2 := by
    linear_combination ((-28) + (-16)*a + (24)*a*a + (-8)*a*a*a*a + (24)*b + (4)*a*b + (-4)*a*a*b) * eq
  have bez : (245618 : ℤ) = (((16489)+((10038)*a))+(((-17334)*a)*a)) * ((((16)+((-5)*a))+(((-22)*a)*a))+(((((4)*a)*a)*a)*a)) + ((((-9103)+((38294)*a))+(((10544)*a)*a))+((((-11556)*a)*a)*a)) * ((((2)+((17)*a))+(((-2)*a)*a))+((((-6)*a)*a)*a)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(3)) p = -1 → (p : ℤ) ∣ ((((((1)*b)*b)+((-3)*b))+(4))+(((1)*a)*a)) →
      (p : ℤ) ∣ (((((((((((60)+(((28)*a)*a))+((((-8)*a)*a)*a))+(((((-20)*a)*a)*a)*a))+((44)*b))+(((-4)*a)*b))+((((12)*a)*a)*b))+((((((-8)*a)*a)*a)*a)*b))+(((24)*b)*b))+((((4)*a)*b)*b))+(((((-4)*a)*a)*b)*b)) → (p : ℤ) ∣ ((((16)+((-5)*a))+(((-22)*a)*a))+(((((4)*a)*a)*a)*a)) → (p : ℤ) ∣ ((((2)+((17)*a))+(((-2)*a)*a))+((((-6)*a)*a)*a)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 245618 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 127, 967] 1 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · norm_num at hJ
    · norm_num at hJ
    · norm_num at hJ
  have mem2 : ((((((1)*b)*b)+((-3)*b))+(4))+(((1)*a)*a)) % 4 ∈ [1, 3] := Adynatos.QuadraticIdentity.restrict 4
    (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (1)) (.var 1))) (.lit (1))) (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (-3)) (.var 1))) (.lit (4))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) [1, 3] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have mem3 : ((((((1)*b)*b)+((-3)*b))+(4))+(((1)*a)*a)) % 9 ∈ [2, 5, 8] := Adynatos.QuadraticIdentity.restrict 9
    (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (1)) (.var 1))) (.lit (1))) (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (-3)) (.var 1))) (.lit (4))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) [2, 5, 8] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have nonneg : 0 ≤ ((((((1)*b)*b)+((-3)*b))+(4))+(((1)*a)*a)) := by nlinarith [sq_nonneg (2*1*b + ((-3))), sq_nonneg (2*4*a + (0))]
  have pos : 0 < ((((((1)*b)*b)+((-3)*b))+(4))+(((1)*a)*a)) := Adynatos.QuadraticIdentity.left_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) nonneg
  have grp2 : ((((((1)*b)*b)+((-3)*b))+(4))+(((1)*a)*a)) % 4 = 1 ∨ ((((((1)*b)*b)+((-3)*b))+(4))+(((1)*a)*a)) % 4 = 3 := by
    generalize ((((((1)*b)*b)+((-3)*b))+(4))+(((1)*a)*a)) % 4 = r at mem2 ⊢
    revert r; decide +kernel
  have grp3 : ((((((1)*b)*b)+((-3)*b))+(4))+(((1)*a)*a)) % 3 = 2 := by
    rw [← Int.emod_emod_of_dvd ((((((1)*b)*b)+((-3)*b))+(4))+(((1)*a)*a)) (by norm_num : (3:ℤ) ∣ 9)]
    generalize ((((((1)*b)*b)+((-3)*b))+(4))+(((1)*a)*a)) % 9 = r at mem3 ⊢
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
theorem AdynatosStep15 : ∀ a b : ℤ, ((1)*a*a*a*a + (1)*a*b*b + (1)*b*b*b + (-1)*b + (2) : ℤ) = 0 → False := by
  intro a b eq
  have iden : ((((((((1)*b)*b)+((2)*b))+(((3)*a)*b))+(3))+((5)*a))+(((3)*a)*a)) * (((((((((((((((108)*a)*a)+((((56)*a)*a)*a))+(((((20)*a)*a)*a)*a))+(64))+((112)*a))+(((-64)*a)*b))+((((-44)*a)*a)*b))+((((((8)*a)*a)*a)*a)*a))+(((((-12)*a)*a)*a)*b))+((-32)*b))+((((((-4)*a)*a)*a)*a)*b))+((((20)*a)*b)*b))+(((((12)*a)*a)*b)*b)) = (((((-9)+((-8)*a))+(((2)*a)*a))+((((3)*a)*a)*a))+(((((2)*a)*a)*a)*a)) ^ 2 + (7) * ((((-5)+((-8)*a))+(((-8)*a)*a))+((((-3)*a)*a)*a)) ^ 2 := by
    linear_combination ((-32) + (-24)*a + (20)*a*a + (12)*a*a*a + (-4)*a*a*a*a + (20)*a*b + (12)*a*a*b) * eq
  have bez : (3704 : ℤ) = (((519)+((982)*a))+(((519)*a)*a)) * (((((-9)+((-8)*a))+(((2)*a)*a))+((((3)*a)*a)*a))+(((((2)*a)*a)*a)*a)) + ((((-1675)+((82)*a))+(((251)*a)*a))+((((346)*a)*a)*a)) * ((((-5)+((-8)*a))+(((-8)*a)*a))+((((-3)*a)*a)*a)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(7)) p = -1 → (p : ℤ) ∣ ((((((((1)*b)*b)+((2)*b))+(((3)*a)*b))+(3))+((5)*a))+(((3)*a)*a)) →
      (p : ℤ) ∣ (((((((((((((((108)*a)*a)+((((56)*a)*a)*a))+(((((20)*a)*a)*a)*a))+(64))+((112)*a))+(((-64)*a)*b))+((((-44)*a)*a)*b))+((((((8)*a)*a)*a)*a)*a))+(((((-12)*a)*a)*a)*b))+((-32)*b))+((((((-4)*a)*a)*a)*a)*b))+((((20)*a)*b)*b))+(((((12)*a)*a)*b)*b)) → (p : ℤ) ∣ (((((-9)+((-8)*a))+(((2)*a)*a))+((((3)*a)*a)*a))+(((((2)*a)*a)*a)*a)) → (p : ℤ) ∣ ((((-5)+((-8)*a))+(((-8)*a)*a))+((((-3)*a)*a)*a)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 3704 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 463] 3 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · norm_num at hJ
    · norm_num at hJ
  have mem7 : ((((((((1)*b)*b)+((2)*b))+(((3)*a)*b))+(3))+((5)*a))+(((3)*a)*a)) % 49 ∈ [5, 12, 19, 21, 26, 33, 40, 47] := Adynatos.QuadraticIdentity.restrict 49
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (-1)) (.var 1))) (.lit (2))) (.add (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (2)) (.var 1))) (.mul (.mul (.lit (3)) (.var 0)) (.var 1))) (.lit (3))) (.mul (.lit (5)) (.var 0))) (.mul (.mul (.lit (3)) (.var 0)) (.var 0))) [5, 12, 19, 21, 26, 33, 40, 47] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have nonneg : 0 ≤ ((((((((1)*b)*b)+((2)*b))+(((3)*a)*b))+(3))+((5)*a))+(((3)*a)*a)) := by nlinarith [sq_nonneg (2*1*b + ((2) + (3)*a)), sq_nonneg (2*3*a + (8))]
  have pos : 0 < ((((((((1)*b)*b)+((2)*b))+(((3)*a)*b))+(3))+((5)*a))+(((3)*a)*a)) := Adynatos.QuadraticIdentity.left_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) nonneg
  have grp7 : ((((((((1)*b)*b)+((2)*b))+(((3)*a)*b))+(3))+((5)*a))+(((3)*a)*a)) % 7 = 5 ∨ ((((((((1)*b)*b)+((2)*b))+(((3)*a)*b))+(3))+((5)*a))+(((3)*a)*a)) % 49 = 21 := by
    rw [← Int.emod_emod_of_dvd ((((((((1)*b)*b)+((2)*b))+(((3)*a)*b))+(3))+((5)*a))+(((3)*a)*a)) (by norm_num : (7:ℤ) ∣ 49)]
    generalize ((((((((1)*b)*b)+((2)*b))+(((3)*a)*b))+(3))+((5)*a))+(((3)*a)*a)) % 49 = r at mem7 ⊢
    revert r; decide +kernel
  rcases grp7 with g7 | g7
  · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
      (Adynatos.QuadraticIdentity.splits (by norm_num) (by omega) 7 [5] (by norm_num)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 7] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
  · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 7 (by omega) iden
      (Adynatos.QuadraticIdentity.splits (by norm_num) (by omega) 7 [3] (by norm_num)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 7] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
theorem AdynatosStep16 : ∀ a b : ℤ, ((4)*a*a*a*a + (2)*a*b + (-4)*a + (1)*b*b*b + (4) : ℤ) = 0 → False := by
  intro a b eq
  have iden : (((((2)*b)+(5))+((-3)*a))+(((3)*a)*a)) * (((((((((300)+((-264)*a))+(((468)*a)*a))+((((-216)*a)*a)*a))+(((((108)*a)*a)*a)*a))+((-120)*b))+(((72)*a)*b))+((((-72)*a)*a)*b))+(((48)*b)*b)) = ((((21)+((27)*a))+(((-27)*a)*a))+((((18)*a)*a)*a)) ^ 2 + (3) * (((15)+((-33)*a))+(((13)*a)*a)) ^ 2 := by
    linear_combination ((96)) * eq
  have bez : (148656 : ℤ) = ((6211)+((-2457)*a)) * ((((21)+((27)*a))+(((-27)*a)*a))+((((18)*a)*a)*a)) + (((1215)+((-5067)*a))+(((3402)*a)*a)) * (((15)+((-33)*a))+(((13)*a)*a)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(3)) p = -1 → (p : ℤ) ∣ (((((2)*b)+(5))+((-3)*a))+(((3)*a)*a)) →
      (p : ℤ) ∣ (((((((((300)+((-264)*a))+(((468)*a)*a))+((((-216)*a)*a)*a))+(((((108)*a)*a)*a)*a))+((-120)*b))+(((72)*a)*b))+((((-72)*a)*a)*b))+(((48)*b)*b)) → (p : ℤ) ∣ ((((21)+((27)*a))+(((-27)*a)*a))+((((18)*a)*a)*a)) → (p : ℤ) ∣ (((15)+((-33)*a))+(((13)*a)*a)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 148656 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 3, 19, 163] 4 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · norm_num at hJ
    · norm_num at hJ
    · norm_num at hJ
    · norm_num at hJ
  have mem2 : (((((2)*b)+(5))+((-3)*a))+(((3)*a)*a)) % 4 ∈ [1, 3] := Adynatos.QuadraticIdentity.restrict 4
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (4)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (2)) (.var 0)) (.var 1))) (.mul (.lit (-4)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.lit (4))) (.add (.add (.add (.mul (.lit (2)) (.var 1)) (.lit (5))) (.mul (.lit (-3)) (.var 0))) (.mul (.mul (.lit (3)) (.var 0)) (.var 0))) [1, 3] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have mem3 : (((((2)*b)+(5))+((-3)*a))+(((3)*a)*a)) % 9 ∈ [2, 5, 8] := Adynatos.QuadraticIdentity.restrict 9
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (4)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (2)) (.var 0)) (.var 1))) (.mul (.lit (-4)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.lit (4))) (.add (.add (.add (.mul (.lit (2)) (.var 1)) (.lit (5))) (.mul (.lit (-3)) (.var 0))) (.mul (.mul (.lit (3)) (.var 0)) (.var 0))) [2, 5, 8] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have hT : 0 ≤ (((((((((300)+((-264)*a))+(((468)*a)*a))+((((-216)*a)*a)*a))+(((((108)*a)*a)*a)*a))+((-120)*b))+(((72)*a)*b))+((((-72)*a)*a)*b))+(((48)*b)*b)) := by
    rcases (show a ≤ 0 ∨ 1 ≤ a by omega) with h | h
    · have hG : 0 ≤ (300) + (-232)*a + (468)*a*a + (-216)*a*a*a + (108)*a*a*a*a := by
        obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ a = (0) - u :=
          ⟨(0) - a, by omega, by omega⟩
        have e : 0 ≤ ((300) + (232)*u + (468)*u^2 + (216)*u^3 + (108)*u^4) := by positivity
        exact e.trans_eq (by ring)
      nlinarith [sq_nonneg (2*4*b + ((-10) + (6)*a + (-6)*a*a)), hG]
    · have hG : 0 ≤ (300) + (-232)*a + (468)*a*a + (-216)*a*a*a + (108)*a*a*a*a := by
        obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ a = (1) + u :=
          ⟨a - (1), by omega, by omega⟩
        have e : 0 ≤ ((428) + (488)*u + (468)*u^2 + (216)*u^3 + (108)*u^4) := by positivity
        exact e.trans_eq (by ring)
      nlinarith [sq_nonneg (2*4*b + ((-10) + (6)*a + (-6)*a*a)), hG]
  have pos : 0 < (((((2)*b)+(5))+((-3)*a))+(((3)*a)*a)) := Adynatos.QuadraticIdentity.right_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) hT
  have grp2 : (((((2)*b)+(5))+((-3)*a))+(((3)*a)*a)) % 4 = 1 ∨ (((((2)*b)+(5))+((-3)*a))+(((3)*a)*a)) % 4 = 3 := by
    generalize (((((2)*b)+(5))+((-3)*a))+(((3)*a)*a)) % 4 = r at mem2 ⊢
    revert r; decide +kernel
  have grp3 : (((((2)*b)+(5))+((-3)*a))+(((3)*a)*a)) % 3 = 2 := by
    rw [← Int.emod_emod_of_dvd (((((2)*b)+(5))+((-3)*a))+(((3)*a)*a)) (by norm_num : (3:ℤ) ∣ 9)]
    generalize (((((2)*b)+(5))+((-3)*a))+(((3)*a)*a)) % 9 = r at mem3 ⊢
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
theorem AdynatosStep17 : ∀ a b : ℤ, ((1)*a*a*a*a + (1)*a*b + (-1)*a + (2)*b*b*b + (1) : ℤ) = 0 → False := by
  intro a b eq
  exact AdynatosStep16 ((1)*a) ((2)*b) (by linear_combination (4) * eq)
theorem AdynatosStep18 : ∀ a b : ℤ, ((2)*a*a*a*a + (1)*a*b + (-1)*a + (1)*b*b*b + (2) : ℤ) = 0 → False := by
  intro a b eq
  have first : ((((6)*b)+(3))+(((4)*a)*a)) % 8 ∈ [7] → False := by
    intro mem2
    have iden : ((((6)*b)+(3))+(((4)*a)*a)) * (((((((9)+((36)*a))+(((24)*a)*a))+(((((16)*a)*a)*a)*a))+((-18)*b))+((((-24)*a)*a)*b))+(((36)*b)*b)) = (((9)+((-18)*a))+((((8)*a)*a)*a)) ^ 2 + (-6) * ((-9)+((6)*a)) ^ 2 := by
      linear_combination ((216)) * eq
    have bez : (27 : ℤ) = (3) * (((9)+((-18)*a))+((((8)*a)*a)*a)) + (((-6)*a)+(((-4)*a)*a)) * ((-9)+((6)*a)) := by ring
    have last : ∀ p : ℕ, p.Prime → jacobiSym (-(-6)) p = -1 → (p : ℤ) ∣ ((((6)*b)+(3))+(((4)*a)*a)) →
        (p : ℤ) ∣ (((((((9)+((36)*a))+(((24)*a)*a))+(((((16)*a)*a)*a)*a))+((-18)*b))+((((-24)*a)*a)*b))+(((36)*b)*b)) → (p : ℤ) ∣ (((9)+((-18)*a))+((((8)*a)*a)*a)) → (p : ℤ) ∣ ((-9)+((6)*a)) → False := by
      intro p hp hJ hH hT hU hV
      have hN : (p : ℤ) ∣ 27 := by
        rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
      have hl := Adynatos.QuadraticIdentity.bounded hp hN [3] 3 (by norm_num) (by norm_num)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl
      · norm_num at hJ
    have mem3 : ((((6)*b)+(3))+(((4)*a)*a)) % 9 ∈ [1, 4, 7] := Adynatos.QuadraticIdentity.restrict 9
      (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.lit (-1)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.lit (2))) (.add (.add (.mul (.lit (6)) (.var 1)) (.lit (3))) (.mul (.mul (.lit (4)) (.var 0)) (.var 0))) [1, 4, 7] [a, b] (by decide)
      (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
    have grp2 : ((((6)*b)+(3))+(((4)*a)*a)) % 8 = 7 := by
      generalize ((((6)*b)+(3))+(((4)*a)*a)) % 8 = r at mem2 ⊢
      revert r; decide +kernel
    have grp3 : ((((6)*b)+(3))+(((4)*a)*a)) % 3 = 1 := by
      rw [← Int.emod_emod_of_dvd ((((6)*b)+(3))+(((4)*a)*a)) (by norm_num : (3:ℤ) ∣ 9)]
      generalize ((((6)*b)+(3))+(((4)*a)*a)) % 9 = r at mem3 ⊢
      revert r; decide +kernel
    obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
      (Adynatos.QuadraticIdentity.symbols 24 [7, 17] (by decide) (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
  have second : ((((((4)*b)*b)+((-5)*b))+(3))+(((4)*a)*a)) % 8 ∈ [3, 7] → False := by
    intro mem2
    have iden : ((((((4)*b)*b)+((-5)*b))+(3))+(((4)*a)*a)) * ((((((((((((-496)+((336)*a))+(((640)*a)*a))+((((-512)*a)*a)*a))+(((((-384)*a)*a)*a)*a))+((-272)*b))+(((256)*a)*b))+((((320)*a)*a)*b))+((((((-512)*a)*a)*a)*a)*b))+(((208)*b)*b))+((((256)*a)*b)*b))+(((((-256)*a)*a)*b)*b)) = ((((52)+((12)*a))+(((-180)*a)*a))+(((((64)*a)*a)*a)*a)) ^ 2 + (1) * ((((-8)+((116)*a))+(((20)*a)*a))+((((-128)*a)*a)*a)) ^ 2 := by
      linear_combination ((-2128) + (-256)*a + (2560)*a*a + (-2048)*a*a*a*a + (832)*b + (1024)*a*b + (-1024)*a*a*b) * eq
    have bez : (142641460 : ℤ) = (((2755639)+((225672)*a))+(((-5724416)*a)*a)) * ((((52)+((12)*a))+(((-180)*a)*a))+(((((64)*a)*a)*a)*a)) + ((((81471)+((6781656)*a))+(((-334384)*a)*a))+((((-2862208)*a)*a)*a)) * ((((-8)+((116)*a))+(((20)*a)*a))+((((-128)*a)*a)*a)) := by ring
    have last : ∀ p : ℕ, p.Prime → jacobiSym (-(1)) p = -1 → (p : ℤ) ∣ ((((((4)*b)*b)+((-5)*b))+(3))+(((4)*a)*a)) →
        (p : ℤ) ∣ ((((((((((((-496)+((336)*a))+(((640)*a)*a))+((((-512)*a)*a)*a))+(((((-384)*a)*a)*a)*a))+((-272)*b))+(((256)*a)*b))+((((320)*a)*a)*b))+((((((-512)*a)*a)*a)*a)*b))+(((208)*b)*b))+((((256)*a)*b)*b))+(((((-256)*a)*a)*b)*b)) → (p : ℤ) ∣ ((((52)+((12)*a))+(((-180)*a)*a))+(((((64)*a)*a)*a)*a)) → (p : ℤ) ∣ ((((-8)+((116)*a))+(((20)*a)*a))+((((-128)*a)*a)*a)) → False := by
      intro p hp hJ hH hT hU hV
      have hN : (p : ℤ) ∣ 142641460 := by
        rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
      have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 5, 13, 41, 13381] 2 (by norm_num) (by norm_num)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl
      · norm_num at hJ
      · norm_num at hJ
      · norm_num at hJ
      · norm_num at hJ
      · norm_num at hJ
    have nonneg : 0 ≤ ((((((4)*b)*b)+((-5)*b))+(3))+(((4)*a)*a)) := by nlinarith [sq_nonneg (2*4*b + ((-5))), sq_nonneg (2*64*a + (0))]
    have pos : 0 < ((((((4)*b)*b)+((-5)*b))+(3))+(((4)*a)*a)) := Adynatos.QuadraticIdentity.left_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) nonneg
    have grp2 : ((((((4)*b)*b)+((-5)*b))+(3))+(((4)*a)*a)) % 4 = 3 := by
      rw [← Int.emod_emod_of_dvd ((((((4)*b)*b)+((-5)*b))+(3))+(((4)*a)*a)) (by norm_num : (4:ℤ) ∣ 8)]
      generalize ((((((4)*b)*b)+((-5)*b))+(3))+(((4)*a)*a)) % 8 = r at mem2 ⊢
      revert r; decide +kernel
    obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
      (Adynatos.QuadraticIdentity.symbols 4 [3] (by decide) (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
  exact (Adynatos.QuadraticIdentity.restrict_or 8 (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.lit (-1)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.lit (2))) (.add (.add (.mul (.lit (6)) (.var 1)) (.lit (3))) (.mul (.mul (.lit (4)) (.var 0)) (.var 0))) (.add (.add (.add (.mul (.mul (.lit (4)) (.var 1)) (.var 1)) (.mul (.lit (-5)) (.var 1))) (.lit (3))) (.mul (.mul (.lit (4)) (.var 0)) (.var 0)))
    [7] [3, 7] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq).elim first second
theorem AdynatosStep19 : ∀ a b : ℤ, ((9)*a*a*a*a + (-3)*a*b + (-9)*a + (-1)*b*b*b + (9) : ℤ) = 0 → False := by
  intro a b eq
  have iden : ((((2)*b)+(-3))+(((2)*a)*a)) * (((((((18)+((24)*a))+(((-24)*a)*a))+(((((8)*a)*a)*a)*a))+((12)*b))+((((-8)*a)*a)*b))+(((8)*b)*b)) = (((6)+((-18)*a))+((((4)*a)*a)*a)) ^ 2 + (6) * ((3)+(((-6)*a)*a)) ^ 2 := by
    linear_combination ((-16)) * eq
  have bez : (138 : ℤ) = ((-9)+((-24)*a)) * (((6)+((-18)*a))+((((4)*a)*a)*a)) + (((64)+((-6)*a))+(((-16)*a)*a)) * ((3)+(((-6)*a)*a)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(6)) p = -1 → (p : ℤ) ∣ ((((2)*b)+(-3))+(((2)*a)*a)) →
      (p : ℤ) ∣ (((((((18)+((24)*a))+(((-24)*a)*a))+(((((8)*a)*a)*a)*a))+((12)*b))+((((-8)*a)*a)*b))+(((8)*b)*b)) → (p : ℤ) ∣ (((6)+((-18)*a))+((((4)*a)*a)*a)) → (p : ℤ) ∣ ((3)+(((-6)*a)*a)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 138 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 3, 23] 1 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · norm_num at hJ
    · norm_num at hJ
    · exact Adynatos.QuadraticIdentity.exclude 23 (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (9)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (-3)) (.var 0)) (.var 1))) (.mul (.lit (-9)) (.var 0))) (.mul (.mul (.mul (.lit (-1)) (.var 1)) (.var 1)) (.var 1))) (.lit (9))) [(.add (.add (.lit (6)) (.mul (.lit (-18)) (.var 0))) (.mul (.mul (.mul (.lit (4)) (.var 0)) (.var 0)) (.var 0))), (.add (.lit (3)) (.mul (.mul (.lit (-6)) (.var 0)) (.var 0)))] [(.add (.add (.mul (.lit (2)) (.var 1)) (.lit (-3))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.lit (18)) (.mul (.lit (24)) (.var 0))) (.mul (.mul (.lit (-24)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (8)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (12)) (.var 1))) (.mul (.mul (.mul (.lit (-8)) (.var 0)) (.var 0)) (.var 1))) (.mul (.mul (.lit (8)) (.var 1)) (.var 1)))] a b
        (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
  have mem2 : ((((2)*b)+(-3))+(((2)*a)*a)) % 8 ∈ [7] := Adynatos.QuadraticIdentity.restrict 8
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (9)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (-3)) (.var 0)) (.var 1))) (.mul (.lit (-9)) (.var 0))) (.mul (.mul (.mul (.lit (-1)) (.var 1)) (.var 1)) (.var 1))) (.lit (9))) (.add (.add (.mul (.lit (2)) (.var 1)) (.lit (-3))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))) [7] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have mem3 : ((((2)*b)+(-3))+(((2)*a)*a)) % 27 ∈ [2, 5, 8, 11, 14, 17, 20, 23, 26] := Adynatos.QuadraticIdentity.restrict 27
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (9)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (-3)) (.var 0)) (.var 1))) (.mul (.lit (-9)) (.var 0))) (.mul (.mul (.mul (.lit (-1)) (.var 1)) (.var 1)) (.var 1))) (.lit (9))) (.add (.add (.mul (.lit (2)) (.var 1)) (.lit (-3))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))) [2, 5, 8, 11, 14, 17, 20, 23, 26] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have hT : 0 ≤ (((((((18)+((24)*a))+(((-24)*a)*a))+(((((8)*a)*a)*a)*a))+((12)*b))+((((-8)*a)*a)*b))+(((8)*b)*b)) := by
    rcases (show a ≤ -3 ∨ 1 ≤ a ∨ a = -2 ∨ a = -1 ∨ a = 0 by omega) with h | h | h | h | h
    · have hG : 0 ≤ (108) + (192)*a + (-144)*a*a + (48)*a*a*a*a := by
        obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ a = (-3) - u :=
          ⟨(-3) - a, by omega, by omega⟩
        have e : 0 ≤ ((2124) + (4128)*u + (2448)*u^2 + (576)*u^3 + (48)*u^4) := by positivity
        exact e.trans_eq (by ring)
      nlinarith [sq_nonneg (2*4*b + ((6) + (-4)*a*a)), hG]
    · have hG : 0 ≤ (108) + (192)*a + (-144)*a*a + (48)*a*a*a*a := by
        obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ a = (1) + u :=
          ⟨a - (1), by omega, by omega⟩
        have e : 0 ≤ ((204) + (96)*u + (144)*u^2 + (192)*u^3 + (48)*u^4) := by positivity
        exact e.trans_eq (by ring)
      nlinarith [sq_nonneg (2*4*b + ((6) + (-4)*a*a)), hG]
    · exact (Adynatos.QuadraticIdentity.off_fibre 17 (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (9)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (-3)) (.var 0)) (.var 1))) (.mul (.lit (-9)) (.var 0))) (.mul (.mul (.mul (.lit (-1)) (.var 1)) (.var 1)) (.var 1))) (.lit (9))) (-2) a b (by decide) (by decide +kernel) h eq).elim
    · exact (Adynatos.QuadraticIdentity.off_fibre 2 (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (9)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (-3)) (.var 0)) (.var 1))) (.mul (.lit (-9)) (.var 0))) (.mul (.mul (.mul (.lit (-1)) (.var 1)) (.var 1)) (.var 1))) (.lit (9))) (-1) a b (by decide) (by decide +kernel) h eq).elim
    · exact (Adynatos.QuadraticIdentity.off_fibre 7 (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (9)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (-3)) (.var 0)) (.var 1))) (.mul (.lit (-9)) (.var 0))) (.mul (.mul (.mul (.lit (-1)) (.var 1)) (.var 1)) (.var 1))) (.lit (9))) (0) a b (by decide) (by decide +kernel) h eq).elim
  have pos : 0 < ((((2)*b)+(-3))+(((2)*a)*a)) := Adynatos.QuadraticIdentity.right_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) hT
  have grp2 : ((((2)*b)+(-3))+(((2)*a)*a)) % 8 = 7 := by
    generalize ((((2)*b)+(-3))+(((2)*a)*a)) % 8 = r at mem2 ⊢
    revert r; decide +kernel
  have grp3 : ((((2)*b)+(-3))+(((2)*a)*a)) % 3 = 2 := by
    rw [← Int.emod_emod_of_dvd ((((2)*b)+(-3))+(((2)*a)*a)) (by norm_num : (3:ℤ) ∣ 27)]
    generalize ((((2)*b)+(-3))+(((2)*a)*a)) % 27 = r at mem3 ⊢
    revert r; decide +kernel
  obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
    (Adynatos.QuadraticIdentity.symbols 24 [23] (by decide) (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
  exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
    (by norm_num)) hU hV
theorem AdynatosStep20 : ∀ a b : ℤ, ((1)*a*a*a*a + (1)*a*b + (-1)*a + (3)*b*b*b + (1) : ℤ) = 0 → False := by
  intro a b eq
  exact AdynatosStep19 ((1)*a) ((-3)*b) (by linear_combination (9) * eq)
theorem AdynatosStep21 : ∀ a b : ℤ, ((36)*a*a*a*a + (6)*a*b + (1)*b*b*b + (36) : ℤ) = 0 → False := by
  intro a b eq
  have iden : ((((1)*b)+(3))+(((2)*a)*a)) * (((((((18)+((12)*a))+(((24)*a)*a))+(((((8)*a)*a)*a)*a))+((-6)*b))+((((-4)*a)*a)*b))+(((2)*b)*b)) = (((3)+((6)*a))+((((4)*a)*a)*a)) ^ 2 + (-3) * ((-3)+(((4)*a)*a)) ^ 2 := by
    linear_combination ((2)) * eq
  have bez : (69 : ℤ) = ((-4)+((12)*a)) * (((3)+((6)*a))+((((4)*a)*a)*a)) + (((-27)+((4)*a))+(((-12)*a)*a)) * ((-3)+(((4)*a)*a)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(-3)) p = -1 → (p : ℤ) ∣ ((((1)*b)+(3))+(((2)*a)*a)) →
      (p : ℤ) ∣ (((((((18)+((12)*a))+(((24)*a)*a))+(((((8)*a)*a)*a)*a))+((-6)*b))+((((-4)*a)*a)*b))+(((2)*b)*b)) → (p : ℤ) ∣ (((3)+((6)*a))+((((4)*a)*a)*a)) → (p : ℤ) ∣ ((-3)+(((4)*a)*a)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 69 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [3, 23] 1 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · norm_num at hJ
    · norm_num at hJ
  have mem2 : ((((1)*b)+(3))+(((2)*a)*a)) % 8 ∈ [1, 5] := Adynatos.QuadraticIdentity.restrict 8
    (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (36)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (6)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.lit (36))) (.add (.add (.mul (.lit (1)) (.var 1)) (.lit (3))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))) [1, 5] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have mem3 : ((((1)*b)+(3))+(((2)*a)*a)) % 27 ∈ [2, 5, 8, 11, 14, 17, 20, 23, 26] := Adynatos.QuadraticIdentity.restrict 27
    (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (36)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (6)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.lit (36))) (.add (.add (.mul (.lit (1)) (.var 1)) (.lit (3))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))) [2, 5, 8, 11, 14, 17, 20, 23, 26] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have grp2 : ((((1)*b)+(3))+(((2)*a)*a)) % 4 = 1 := by
    rw [← Int.emod_emod_of_dvd ((((1)*b)+(3))+(((2)*a)*a)) (by norm_num : (4:ℤ) ∣ 8)]
    generalize ((((1)*b)+(3))+(((2)*a)*a)) % 8 = r at mem2 ⊢
    revert r; decide +kernel
  have grp3 : ((((1)*b)+(3))+(((2)*a)*a)) % 3 = 2 := by
    rw [← Int.emod_emod_of_dvd ((((1)*b)+(3))+(((2)*a)*a)) (by norm_num : (3:ℤ) ∣ 27)]
    generalize ((((1)*b)+(3))+(((2)*a)*a)) % 27 = r at mem3 ⊢
    revert r; decide +kernel
  obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
    (Adynatos.QuadraticIdentity.symbols 12 [5, 7] (by decide) (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
  exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
    (by norm_num)) hU hV
theorem AdynatosStep22 : ∀ a b : ℤ, ((1)*a*a*a*a + (1)*a*b + (6)*b*b*b + (1) : ℤ) = 0 → False := by
  intro a b eq
  exact AdynatosStep21 ((1)*a) ((6)*b) (by linear_combination (36) * eq)
theorem AdynatosStep23 : ∀ a b : ℤ, ((16)*a*a*a*a + (16)*a + (1)*b*b*b + (-1)*b*b + (-16) : ℤ) = 0 → False := by
  intro a b eq
  have iden : (((((((3)*b)*b)+((-2)*b))+(4))+((-4)*a))+(((4)*a)*a)) * ((((((((((((-756)+((324)*a))+(((1404)*a)*a))+((((-864)*a)*a)*a))+(((((1728)*a)*a)*a)*a))+((4158)*b))+(((-4104)*a)*b))+((((216)*a)*a)*b))+((((((-3888)*a)*a)*a)*a)*b))+(((-378)*b)*b))+((((324)*a)*b)*b))+(((((-324)*a)*a)*b)*b)) = (((-432)+((432)*a))+(((((432)*a)*a)*a)*a)) ^ 2 + (3) * ((((-36)+((36)*a))+(((-36)*a)*a))+((((24)*a)*a)*a)) ^ 2 := by
    linear_combination ((12096) + (-11988)*a + (324)*a*a + (-11664)*a*a*a*a + (-1134)*b + (972)*a*b + (-972)*a*a*b) * eq
  have bez : (7344 : ℤ) = (((25)+((-20)*a))+(((4)*a)*a)) * (((-432)+((432)*a))+(((((432)*a)*a)*a)*a)) + ((((-504)+((36)*a))+(((252)*a)*a))+((((-72)*a)*a)*a)) * ((((-36)+((36)*a))+(((-36)*a)*a))+((((24)*a)*a)*a)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(3)) p = -1 → (p : ℤ) ∣ (((((((3)*b)*b)+((-2)*b))+(4))+((-4)*a))+(((4)*a)*a)) →
      (p : ℤ) ∣ ((((((((((((-756)+((324)*a))+(((1404)*a)*a))+((((-864)*a)*a)*a))+(((((1728)*a)*a)*a)*a))+((4158)*b))+(((-4104)*a)*b))+((((216)*a)*a)*b))+((((((-3888)*a)*a)*a)*a)*b))+(((-378)*b)*b))+((((324)*a)*b)*b))+(((((-324)*a)*a)*b)*b)) → (p : ℤ) ∣ (((-432)+((432)*a))+(((((432)*a)*a)*a)*a)) → (p : ℤ) ∣ ((((-36)+((36)*a))+(((-36)*a)*a))+((((24)*a)*a)*a)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 7344 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 3, 17] 4 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · norm_num at hJ
    · norm_num at hJ
    · exact Adynatos.QuadraticIdentity.exclude 17 (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (16)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.lit (16)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.mul (.lit (-1)) (.var 1)) (.var 1))) (.lit (-16))) [(.add (.add (.lit (-432)) (.mul (.lit (432)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (432)) (.var 0)) (.var 0)) (.var 0)) (.var 0))), (.add (.add (.add (.lit (-36)) (.mul (.lit (36)) (.var 0))) (.mul (.mul (.lit (-36)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (24)) (.var 0)) (.var 0)) (.var 0)))] [(.add (.add (.add (.add (.mul (.mul (.lit (3)) (.var 1)) (.var 1)) (.mul (.lit (-2)) (.var 1))) (.lit (4))) (.mul (.lit (-4)) (.var 0))) (.mul (.mul (.lit (4)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.lit (-756)) (.mul (.lit (324)) (.var 0))) (.mul (.mul (.lit (1404)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (-864)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (1728)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (4158)) (.var 1))) (.mul (.mul (.lit (-4104)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (216)) (.var 0)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.mul (.mul (.lit (-3888)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 1))) (.mul (.mul (.lit (-378)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.lit (324)) (.var 0)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-324)) (.var 0)) (.var 0)) (.var 1)) (.var 1)))] a b
        (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
  have mem2 : (((((((3)*b)*b)+((-2)*b))+(4))+((-4)*a))+(((4)*a)*a)) % 16 ∈ [4, 5, 12, 13] := Adynatos.QuadraticIdentity.restrict 16
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (16)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.lit (16)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.mul (.lit (-1)) (.var 1)) (.var 1))) (.lit (-16))) (.add (.add (.add (.add (.mul (.mul (.lit (3)) (.var 1)) (.var 1)) (.mul (.lit (-2)) (.var 1))) (.lit (4))) (.mul (.lit (-4)) (.var 0))) (.mul (.mul (.lit (4)) (.var 0)) (.var 0))) [4, 5, 12, 13] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have mem3 : (((((((3)*b)*b)+((-2)*b))+(4))+((-4)*a))+(((4)*a)*a)) % 27 ∈ [17, 18, 26] := Adynatos.QuadraticIdentity.restrict 27
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (16)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.lit (16)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.mul (.lit (-1)) (.var 1)) (.var 1))) (.lit (-16))) (.add (.add (.add (.add (.mul (.mul (.lit (3)) (.var 1)) (.var 1)) (.mul (.lit (-2)) (.var 1))) (.lit (4))) (.mul (.lit (-4)) (.var 0))) (.mul (.mul (.lit (4)) (.var 0)) (.var 0))) [17, 18, 26] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have nonneg : 0 ≤ (((((((3)*b)*b)+((-2)*b))+(4))+((-4)*a))+(((4)*a)*a)) := by nlinarith [sq_nonneg (2*3*b + ((-2))), sq_nonneg (2*48*a + (-48))]
  have pos : 0 < (((((((3)*b)*b)+((-2)*b))+(4))+((-4)*a))+(((4)*a)*a)) := Adynatos.QuadraticIdentity.left_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) nonneg
  have grp2 : (((((((3)*b)*b)+((-2)*b))+(4))+((-4)*a))+(((4)*a)*a)) % 4 = 1 ∨ (((((((3)*b)*b)+((-2)*b))+(4))+((-4)*a))+(((4)*a)*a)) % 16 = 4 ∨ (((((((3)*b)*b)+((-2)*b))+(4))+((-4)*a))+(((4)*a)*a)) % 16 = 12 := by
    rw [← Int.emod_emod_of_dvd (((((((3)*b)*b)+((-2)*b))+(4))+((-4)*a))+(((4)*a)*a)) (by norm_num : (4:ℤ) ∣ 16)]
    generalize (((((((3)*b)*b)+((-2)*b))+(4))+((-4)*a))+(((4)*a)*a)) % 16 = r at mem2 ⊢
    revert r; decide +kernel
  have grp3 : (((((((3)*b)*b)+((-2)*b))+(4))+((-4)*a))+(((4)*a)*a)) % 3 = 2 ∨ (((((((3)*b)*b)+((-2)*b))+(4))+((-4)*a))+(((4)*a)*a)) % 27 = 18 := by
    rw [← Int.emod_emod_of_dvd (((((((3)*b)*b)+((-2)*b))+(4))+((-4)*a))+(((4)*a)*a)) (by norm_num : (3:ℤ) ∣ 27)]
    generalize (((((((3)*b)*b)+((-2)*b))+(4))+((-4)*a))+(((4)*a)*a)) % 27 = r at mem3 ⊢
    revert r; decide +kernel
  rcases grp2 with g2 | g2 | g2
  · rcases grp3 with g3 | g3
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 12 [5] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 9 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 12 [5] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
  · rcases grp3 with g3 | g3
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 4 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 12 [5] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 36 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 12 [5] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
  · rcases grp3 with g3 | g3
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 4 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 12 [11] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 36 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 12 [11] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
theorem AdynatosStep24 : ∀ a b : ℤ, ((1)*a*a*a*a + (1)*a + (4)*b*b*b + (-1)*b*b + (-1) : ℤ) = 0 → False := by
  intro a b eq
  exact AdynatosStep23 ((1)*a) ((4)*b) (by linear_combination (16) * eq)
theorem AdynatosStep25 : ∀ a b : ℤ, ((3)*a*a*a*a + (1)*a*b + (1)*b*b*b + (1)*b + (1) : ℤ) = 0 → False := by
  intro a b eq
  have iden : ((((6)*b)+(5))+(((-4)*a)*a)) * (((((((-61)+((-36)*a))+(((40)*a)*a))+(((((-16)*a)*a)*a)*a))+((30)*b))+((((-24)*a)*a)*b))+(((-36)*b)*b)) = (((-3)+((-26)*a))+((((-8)*a)*a)*a)) ^ 2 + (-2) * (((7)+((12)*a))+(((-2)*a)*a)) ^ 2 := by
    linear_combination ((-216)) * eq
  have bez : (171 : ℤ) = ((13)+((-2)*a)) * (((-3)+((-26)*a))+((((-8)*a)*a)*a)) + (((30)+((-4)*a))+(((8)*a)*a)) * (((7)+((12)*a))+(((-2)*a)*a)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(-2)) p = -1 → (p : ℤ) ∣ ((((6)*b)+(5))+(((-4)*a)*a)) →
      (p : ℤ) ∣ (((((((-61)+((-36)*a))+(((40)*a)*a))+(((((-16)*a)*a)*a)*a))+((30)*b))+((((-24)*a)*a)*b))+(((-36)*b)*b)) → (p : ℤ) ∣ (((-3)+((-26)*a))+((((-8)*a)*a)*a)) → (p : ℤ) ∣ (((7)+((12)*a))+(((-2)*a)*a)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 171 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [3, 19] 2 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact Adynatos.QuadraticIdentity.exclude 3 (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (3)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (1)) (.var 1))) (.lit (1))) [(.add (.add (.lit (-3)) (.mul (.lit (-26)) (.var 0))) (.mul (.mul (.mul (.lit (-8)) (.var 0)) (.var 0)) (.var 0))), (.add (.add (.lit (7)) (.mul (.lit (12)) (.var 0))) (.mul (.mul (.lit (-2)) (.var 0)) (.var 0)))] [(.add (.add (.mul (.lit (6)) (.var 1)) (.lit (5))) (.mul (.mul (.lit (-4)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.lit (-61)) (.mul (.lit (-36)) (.var 0))) (.mul (.mul (.lit (40)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-16)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (30)) (.var 1))) (.mul (.mul (.mul (.lit (-24)) (.var 0)) (.var 0)) (.var 1))) (.mul (.mul (.lit (-36)) (.var 1)) (.var 1)))] a b
        (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
    · exact Adynatos.QuadraticIdentity.exclude 19 (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (3)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (1)) (.var 1))) (.lit (1))) [(.add (.add (.lit (-3)) (.mul (.lit (-26)) (.var 0))) (.mul (.mul (.mul (.lit (-8)) (.var 0)) (.var 0)) (.var 0))), (.add (.add (.lit (7)) (.mul (.lit (12)) (.var 0))) (.mul (.mul (.lit (-2)) (.var 0)) (.var 0)))] [(.add (.add (.mul (.lit (6)) (.var 1)) (.lit (5))) (.mul (.mul (.lit (-4)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.lit (-61)) (.mul (.lit (-36)) (.var 0))) (.mul (.mul (.lit (40)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (-16)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (30)) (.var 1))) (.mul (.mul (.mul (.lit (-24)) (.var 0)) (.var 0)) (.var 1))) (.mul (.mul (.lit (-36)) (.var 1)) (.var 1)))] a b
        (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
  have mem2 : ((((6)*b)+(5))+(((-4)*a)*a)) % 8 ∈ [5] := Adynatos.QuadraticIdentity.restrict 8
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (3)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (1)) (.var 1))) (.lit (1))) (.add (.add (.mul (.lit (6)) (.var 1)) (.lit (5))) (.mul (.mul (.lit (-4)) (.var 0)) (.var 0))) [5] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have grp2 : ((((6)*b)+(5))+(((-4)*a)*a)) % 8 = 5 := by
    generalize ((((6)*b)+(5))+(((-4)*a)*a)) % 8 = r at mem2 ⊢
    revert r; decide +kernel
  obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
    (Adynatos.QuadraticIdentity.symbols 8 [3, 5] (by decide) (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
  exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2] 8 (by norm_num) (by norm_num)
    (by norm_num)) hU hV
theorem AdynatosStep26 : ∀ a b : ℤ, ((8)*a*a*a*a + (8)*a + (1)*b*b*b + (-2)*b + (-8) : ℤ) = 0 → False := by
  intro a b eq
  have iden : ((((1)*b)+(-2))+((4)*a)) * ((((((-4)+((32)*a))+(((-32)*a)*a))+((-4)*b))+(((8)*a)*b))+(((-2)*b)*b)) = (((-8)+((16)*a))+(((-4)*a)*a)) ^ 2 + (-2) * ((-6)+((8)*a)) ^ 2 := by
    linear_combination ((-2)) * eq
  have bez : (14 : ℤ) = (8) * (((-8)+((16)*a))+(((-4)*a)*a)) + ((-13)+((4)*a)) * ((-6)+((8)*a)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(-2)) p = -1 → (p : ℤ) ∣ ((((1)*b)+(-2))+((4)*a)) →
      (p : ℤ) ∣ ((((((-4)+((32)*a))+(((-32)*a)*a))+((-4)*b))+(((8)*a)*b))+(((-2)*b)*b)) → (p : ℤ) ∣ (((-8)+((16)*a))+(((-4)*a)*a)) → (p : ℤ) ∣ ((-6)+((8)*a)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 14 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 7] 1 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · norm_num at hJ
    · norm_num at hJ
  have mem2 : ((((1)*b)+(-2))+((4)*a)) % 32 ∈ [6, 10, 22, 26] := Adynatos.QuadraticIdentity.restrict 32
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (8)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.lit (8)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (-2)) (.var 1))) (.lit (-8))) (.add (.add (.mul (.lit (1)) (.var 1)) (.lit (-2))) (.mul (.lit (4)) (.var 0))) [6, 10, 22, 26] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have grp2 : ((((1)*b)+(-2))+((4)*a)) % 16 = 6 ∨ ((((1)*b)+(-2))+((4)*a)) % 16 = 10 := by
    rw [← Int.emod_emod_of_dvd ((((1)*b)+(-2))+((4)*a)) (by norm_num : (16:ℤ) ∣ 32)]
    generalize ((((1)*b)+(-2))+((4)*a)) % 32 = r at mem2 ⊢
    revert r; decide +kernel
  rcases grp2 with g2 | g2
  · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 2 (by omega) iden
      (Adynatos.QuadraticIdentity.symbols 8 [3, 5] (by decide) (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
  · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 2 (by omega) iden
      (Adynatos.QuadraticIdentity.symbols 8 [3, 5] (by decide) (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
theorem AdynatosStep27 : ∀ a b : ℤ, ((1)*a*a*a*a + (1)*a + (8)*b*b*b + (-1)*b + (-1) : ℤ) = 0 → False := by
  intro a b eq
  exact AdynatosStep26 ((1)*a) ((4)*b) (by linear_combination (8) * eq)
theorem AdynatosStep28 : ∀ a b : ℤ, ((12)*a*a*a*a + (2)*a*b + (1)*b*b*b + (-4) : ℤ) = 0 → False := by
  intro a b eq
  have iden : ((((1)*b)+(1))+(((2)*a)*a)) * (((((((2)+((4)*a))+(((8)*a)*a))+(((((8)*a)*a)*a)*a))+((-2)*b))+((((-4)*a)*a)*b))+(((2)*b)*b)) = (((-3)+((-2)*a))+((((4)*a)*a)*a)) ^ 2 + (1) * (((1)+((-4)*a))+(((-4)*a)*a)) ^ 2 := by
    linear_combination ((2)) * eq
  have bez : (103 : ℤ) = ((-28)+((-12)*a)) * (((-3)+((-2)*a))+((((4)*a)*a)*a)) + (((19)+((-16)*a))+(((-12)*a)*a)) * (((1)+((-4)*a))+(((-4)*a)*a)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(1)) p = -1 → (p : ℤ) ∣ ((((1)*b)+(1))+(((2)*a)*a)) →
      (p : ℤ) ∣ (((((((2)+((4)*a))+(((8)*a)*a))+(((((8)*a)*a)*a)*a))+((-2)*b))+((((-4)*a)*a)*b))+(((2)*b)*b)) → (p : ℤ) ∣ (((-3)+((-2)*a))+((((4)*a)*a)*a)) → (p : ℤ) ∣ (((1)+((-4)*a))+(((-4)*a)*a)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 103 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [103] 1 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl
    · exact Adynatos.QuadraticIdentity.exclude 103 (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (12)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (2)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.lit (-4))) [(.add (.add (.lit (-3)) (.mul (.lit (-2)) (.var 0))) (.mul (.mul (.mul (.lit (4)) (.var 0)) (.var 0)) (.var 0))), (.add (.add (.lit (1)) (.mul (.lit (-4)) (.var 0))) (.mul (.mul (.lit (-4)) (.var 0)) (.var 0)))] [(.add (.add (.mul (.lit (1)) (.var 1)) (.lit (1))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.lit (2)) (.mul (.lit (4)) (.var 0))) (.mul (.mul (.lit (8)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (8)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (-2)) (.var 1))) (.mul (.mul (.mul (.lit (-4)) (.var 0)) (.var 0)) (.var 1))) (.mul (.mul (.lit (2)) (.var 1)) (.var 1)))] a b
        (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
  have mem2 : ((((1)*b)+(1))+(((2)*a)*a)) % 8 ∈ [3, 7] := Adynatos.QuadraticIdentity.restrict 8
    (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (12)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (2)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.lit (-4))) (.add (.add (.mul (.lit (1)) (.var 1)) (.lit (1))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))) [3, 7] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have hT : 0 ≤ (((((((2)+((4)*a))+(((8)*a)*a))+(((((8)*a)*a)*a)*a))+((-2)*b))+((((-4)*a)*a)*b))+(((2)*b)*b)) := by
    rcases (show a ≤ -1 ∨ 0 ≤ a by omega) with h | h
    · have hG : 0 ≤ (3) + (8)*a + (12)*a*a + (12)*a*a*a*a := by
        obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ a = (-1) - u :=
          ⟨(-1) - a, by omega, by omega⟩
        have e : 0 ≤ ((19) + (64)*u + (84)*u^2 + (48)*u^3 + (12)*u^4) := by positivity
        exact e.trans_eq (by ring)
      nlinarith [sq_nonneg (2*1*b + ((-1) + (-2)*a*a)), hG]
    · have hG : 0 ≤ (3) + (8)*a + (12)*a*a + (12)*a*a*a*a := by
        obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ a = (0) + u :=
          ⟨a - (0), by omega, by omega⟩
        have e : 0 ≤ ((3) + (8)*u + (12)*u^2 + (12)*u^4) := by positivity
        exact e.trans_eq (by ring)
      nlinarith [sq_nonneg (2*1*b + ((-1) + (-2)*a*a)), hG]
  have pos : 0 < ((((1)*b)+(1))+(((2)*a)*a)) := Adynatos.QuadraticIdentity.right_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) hT
  have grp2 : ((((1)*b)+(1))+(((2)*a)*a)) % 4 = 3 := by
    rw [← Int.emod_emod_of_dvd ((((1)*b)+(1))+(((2)*a)*a)) (by norm_num : (4:ℤ) ∣ 8)]
    generalize ((((1)*b)+(1))+(((2)*a)*a)) % 8 = r at mem2 ⊢
    revert r; decide +kernel
  obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
    (Adynatos.QuadraticIdentity.symbols 4 [3] (by decide) (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
  exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2] 8 (by norm_num) (by norm_num)
    (by norm_num)) hU hV
theorem AdynatosStep29 : ∀ a b : ℤ, ((3)*a*a*a*a + (1)*a*b + (2)*b*b*b + (-1) : ℤ) = 0 → False := by
  intro a b eq
  exact AdynatosStep28 ((1)*a) ((2)*b) (by linear_combination (4) * eq)
theorem AdynatosStep30 : ∀ a b : ℤ, ((4)*a*a*a*a + (4)*a + (1)*b*b*b + (6)*b + (-4) : ℤ) = 0 → False := by
  intro a b eq
  have iden : ((((((((1)*b)*b)+((-1)*b))+(((-2)*a)*b))+(4))+((-2)*a))+(((4)*a)*a)) * ((((((((((((14)+((36)*a))+(((4)*a)*a))+((((-16)*a)*a)*a))+(((((12)*a)*a)*a)*a))+((8)*b))+(((2)*a)*b))+((((((-8)*a)*a)*a)*a)*a))+(((((8)*a)*a)*a)*b))+((((((-4)*a)*a)*a)*a)*b))+(((3)*b)*b))+((((6)*a)*b)*b)) = ((((-8)+((-2)*a))+((((-8)*a)*a)*a))+(((((4)*a)*a)*a)*a)) ^ 2 + (3) * ((((2)+((2)*a))+(((-2)*a)*a))+((((4)*a)*a)*a)) ^ 2 := by
    linear_combination ((5) + (-10)*a + (-12)*a*a + (8)*a*a*a + (-4)*a*a*a*a + (3)*b + (6)*a*b) * eq
  have bez : (138 : ℤ) = (((-17)+((17)*a))+(((6)*a)*a)) * ((((-8)+((-2)*a))+((((-8)*a)*a)*a))+(((((4)*a)*a)*a)*a)) + ((((1)+((50)*a))+(((-8)*a)*a))+((((-6)*a)*a)*a)) * ((((2)+((2)*a))+(((-2)*a)*a))+((((4)*a)*a)*a)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(3)) p = -1 → (p : ℤ) ∣ ((((((((1)*b)*b)+((-1)*b))+(((-2)*a)*b))+(4))+((-2)*a))+(((4)*a)*a)) →
      (p : ℤ) ∣ ((((((((((((14)+((36)*a))+(((4)*a)*a))+((((-16)*a)*a)*a))+(((((12)*a)*a)*a)*a))+((8)*b))+(((2)*a)*b))+((((((-8)*a)*a)*a)*a)*a))+(((((8)*a)*a)*a)*b))+((((((-4)*a)*a)*a)*a)*b))+(((3)*b)*b))+((((6)*a)*b)*b)) → (p : ℤ) ∣ ((((-8)+((-2)*a))+((((-8)*a)*a)*a))+(((((4)*a)*a)*a)*a)) → (p : ℤ) ∣ ((((2)+((2)*a))+(((-2)*a)*a))+((((4)*a)*a)*a)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 138 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 3, 23] 1 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · norm_num at hJ
    · norm_num at hJ
    · exact Adynatos.QuadraticIdentity.exclude 23 (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (4)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.lit (4)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (6)) (.var 1))) (.lit (-4))) [(.add (.add (.add (.lit (-8)) (.mul (.lit (-2)) (.var 0))) (.mul (.mul (.mul (.lit (-8)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (4)) (.var 0)) (.var 0)) (.var 0)) (.var 0))), (.add (.add (.add (.lit (2)) (.mul (.lit (2)) (.var 0))) (.mul (.mul (.lit (-2)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (4)) (.var 0)) (.var 0)) (.var 0)))] [(.add (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (-1)) (.var 1))) (.mul (.mul (.lit (-2)) (.var 0)) (.var 1))) (.lit (4))) (.mul (.lit (-2)) (.var 0))) (.mul (.mul (.lit (4)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.lit (14)) (.mul (.lit (36)) (.var 0))) (.mul (.mul (.lit (4)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (-16)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (12)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (8)) (.var 1))) (.mul (.mul (.lit (2)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.mul (.mul (.lit (-8)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (8)) (.var 0)) (.var 0)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.mul (.mul (.lit (-4)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 1))) (.mul (.mul (.lit (3)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.lit (6)) (.var 0)) (.var 1)) (.var 1)))] a b
        (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
  have mem2 : ((((((((1)*b)*b)+((-1)*b))+(((-2)*a)*b))+(4))+((-2)*a))+(((4)*a)*a)) % 32 ∈ [6, 8, 14, 22, 24, 30] := Adynatos.QuadraticIdentity.restrict 32
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (4)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.lit (4)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (6)) (.var 1))) (.lit (-4))) (.add (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (-1)) (.var 1))) (.mul (.mul (.lit (-2)) (.var 0)) (.var 1))) (.lit (4))) (.mul (.lit (-2)) (.var 0))) (.mul (.mul (.lit (4)) (.var 0)) (.var 0))) [6, 8, 14, 22, 24, 30] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have mem3 : ((((((((1)*b)*b)+((-1)*b))+(((-2)*a)*b))+(4))+((-2)*a))+(((4)*a)*a)) % 9 ∈ [1, 4, 7] := Adynatos.QuadraticIdentity.restrict 9
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (4)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.lit (4)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (6)) (.var 1))) (.lit (-4))) (.add (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (-1)) (.var 1))) (.mul (.mul (.lit (-2)) (.var 0)) (.var 1))) (.lit (4))) (.mul (.lit (-2)) (.var 0))) (.mul (.mul (.lit (4)) (.var 0)) (.var 0))) [1, 4, 7] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have nonneg : 0 ≤ ((((((((1)*b)*b)+((-1)*b))+(((-2)*a)*b))+(4))+((-2)*a))+(((4)*a)*a)) := by nlinarith [sq_nonneg (2*1*b + ((-1) + (-2)*a)), sq_nonneg (2*12*a + (-12))]
  have pos : 0 < ((((((((1)*b)*b)+((-1)*b))+(((-2)*a)*b))+(4))+((-2)*a))+(((4)*a)*a)) := Adynatos.QuadraticIdentity.left_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) nonneg
  have grp2 : ((((((((1)*b)*b)+((-1)*b))+(((-2)*a)*b))+(4))+((-2)*a))+(((4)*a)*a)) % 8 = 6 ∨ ((((((((1)*b)*b)+((-1)*b))+(((-2)*a)*b))+(4))+((-2)*a))+(((4)*a)*a)) % 32 = 8 ∨ ((((((((1)*b)*b)+((-1)*b))+(((-2)*a)*b))+(4))+((-2)*a))+(((4)*a)*a)) % 32 = 24 := by
    rw [← Int.emod_emod_of_dvd ((((((((1)*b)*b)+((-1)*b))+(((-2)*a)*b))+(4))+((-2)*a))+(((4)*a)*a)) (by norm_num : (8:ℤ) ∣ 32)]
    generalize ((((((((1)*b)*b)+((-1)*b))+(((-2)*a)*b))+(4))+((-2)*a))+(((4)*a)*a)) % 32 = r at mem2 ⊢
    revert r; decide +kernel
  have grp3 : ((((((((1)*b)*b)+((-1)*b))+(((-2)*a)*b))+(4))+((-2)*a))+(((4)*a)*a)) % 3 = 1 := by
    rw [← Int.emod_emod_of_dvd ((((((((1)*b)*b)+((-1)*b))+(((-2)*a)*b))+(4))+((-2)*a))+(((4)*a)*a)) (by norm_num : (3:ℤ) ∣ 9)]
    generalize ((((((((1)*b)*b)+((-1)*b))+(((-2)*a)*b))+(4))+((-2)*a))+(((4)*a)*a)) % 9 = r at mem3 ⊢
    revert r; decide +kernel
  rcases grp2 with g2 | g2 | g2
  · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 2 (by omega) iden
      (Adynatos.QuadraticIdentity.symbols 12 [11] (by decide) (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
  · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 8 (by omega) iden
      (Adynatos.QuadraticIdentity.symbols 12 [5] (by decide) (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
  · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 8 (by omega) iden
      (Adynatos.QuadraticIdentity.symbols 12 [11] (by decide) (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
theorem AdynatosStep31 : ∀ a b : ℤ, ((1)*a*a*a*a + (1)*a + (2)*b*b*b + (3)*b + (-1) : ℤ) = 0 → False := by
  intro a b eq
  exact AdynatosStep30 ((1)*a) ((2)*b) (by linear_combination (4) * eq)
theorem AdynatosStep32 : ∀ a b : ℤ, ((2)*a*a*a*a + (-1)*a*b + (-1)*b*b*b + (3) : ℤ) = 0 → False := by
  intro a b eq
  have iden : (((((2)*b)+(1))+((2)*a))+(((2)*a)*a)) * (((((((((2)+((16)*a))+(((16)*a)*a))+((((16)*a)*a)*a))+(((((8)*a)*a)*a)*a))+((-4)*b))+(((-8)*a)*b))+((((-8)*a)*a)*b))+(((8)*b)*b)) = ((((-5)+((4)*a))+(((6)*a)*a))+((((4)*a)*a)*a)) ^ 2 + (1) * (((-5)+((-6)*a))+(((-6)*a)*a)) ^ 2 := by
    linear_combination ((-16)) * eq
  have bez : (250 : ℤ) = ((-36)+((9)*a)) * ((((-5)+((4)*a))+(((6)*a)*a))+((((4)*a)*a)*a)) + (((-14)+((-21)*a))+(((6)*a)*a)) * (((-5)+((-6)*a))+(((-6)*a)*a)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(1)) p = -1 → (p : ℤ) ∣ (((((2)*b)+(1))+((2)*a))+(((2)*a)*a)) →
      (p : ℤ) ∣ (((((((((2)+((16)*a))+(((16)*a)*a))+((((16)*a)*a)*a))+(((((8)*a)*a)*a)*a))+((-4)*b))+(((-8)*a)*b))+((((-8)*a)*a)*b))+(((8)*b)*b)) → (p : ℤ) ∣ ((((-5)+((4)*a))+(((6)*a)*a))+((((4)*a)*a)*a)) → (p : ℤ) ∣ (((-5)+((-6)*a))+(((-6)*a)*a)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 250 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 5] 3 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · norm_num at hJ
    · norm_num at hJ
  have mem2 : (((((2)*b)+(1))+((2)*a))+(((2)*a)*a)) % 4 ∈ [3] := Adynatos.QuadraticIdentity.restrict 4
    (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (-1)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (-1)) (.var 1)) (.var 1)) (.var 1))) (.lit (3))) (.add (.add (.add (.mul (.lit (2)) (.var 1)) (.lit (1))) (.mul (.lit (2)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))) [3] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have hT : 0 ≤ (((((((((2)+((16)*a))+(((16)*a)*a))+((((16)*a)*a)*a))+(((((8)*a)*a)*a)*a))+((-4)*b))+(((-8)*a)*b))+((((-8)*a)*a)*b))+(((8)*b)*b)) := by
    rcases (show a ≤ -2 ∨ 0 ≤ a ∨ a = -1 by omega) with h | h | h
    · have hG : 0 ≤ (12) + (112)*a + (96)*a*a + (96)*a*a*a + (48)*a*a*a*a := by
        obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ a = (-2) - u :=
          ⟨(-2) - a, by omega, by omega⟩
        have e : 0 ≤ ((172) + (656)*u + (672)*u^2 + (288)*u^3 + (48)*u^4) := by positivity
        exact e.trans_eq (by ring)
      nlinarith [sq_nonneg (2*4*b + ((-2) + (-4)*a + (-4)*a*a)), hG]
    · have hG : 0 ≤ (12) + (112)*a + (96)*a*a + (96)*a*a*a + (48)*a*a*a*a := by
        obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ a = (0) + u :=
          ⟨a - (0), by omega, by omega⟩
        have e : 0 ≤ ((12) + (112)*u + (96)*u^2 + (96)*u^3 + (48)*u^4) := by positivity
        exact e.trans_eq (by ring)
      nlinarith [sq_nonneg (2*4*b + ((-2) + (-4)*a + (-4)*a*a)), hG]
    · exact (Adynatos.QuadraticIdentity.off_fibre 2 (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (-1)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (-1)) (.var 1)) (.var 1)) (.var 1))) (.lit (3))) (-1) a b (by decide) (by decide +kernel) h eq).elim
  have pos : 0 < (((((2)*b)+(1))+((2)*a))+(((2)*a)*a)) := Adynatos.QuadraticIdentity.right_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) hT
  have grp2 : (((((2)*b)+(1))+((2)*a))+(((2)*a)*a)) % 4 = 3 := by
    generalize (((((2)*b)+(1))+((2)*a))+(((2)*a)*a)) % 4 = r at mem2 ⊢
    revert r; decide +kernel
  obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
    (Adynatos.QuadraticIdentity.symbols 4 [3] (by decide) (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
  exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2] 8 (by norm_num) (by norm_num)
    (by norm_num)) hU hV
theorem AdynatosStep33 : ∀ a b : ℤ, ((2)*a*a*a*a + (1)*a*b + (1)*b*b*b + (3) : ℤ) = 0 → False := by
  intro a b eq
  exact AdynatosStep32 ((1)*a) ((-1)*b) (by linear_combination (1) * eq)
theorem AdynatosStep34 : ∀ a b : ℤ, ((1)*a*a*a*a + (2)*a + (1)*b*b*b + (4)*b + (-1) : ℤ) = 0 → False := by
  intro a b eq
  have iden : ((((1)*b)+(-1))+((-2)*a)) * ((((((-5)+((-4)*a))+(((-4)*a)*a))+((-1)*b))+(((-2)*a)*b))+(((-1)*b)*b)) = (((-2)+((-4)*a))+(((-1)*a)*a)) ^ 2 + (-2) * ((-2)*a) ^ 2 := by
    linear_combination ((-1)) * eq
  have bez : (4 : ℤ) = (-2) * (((-2)+((-4)*a))+(((-1)*a)*a)) + ((4)+((1)*a)) * ((-2)*a) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(-2)) p = -1 → (p : ℤ) ∣ ((((1)*b)+(-1))+((-2)*a)) →
      (p : ℤ) ∣ ((((((-5)+((-4)*a))+(((-4)*a)*a))+((-1)*b))+(((-2)*a)*b))+(((-1)*b)*b)) → (p : ℤ) ∣ (((-2)+((-4)*a))+(((-1)*a)*a)) → (p : ℤ) ∣ ((-2)*a) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 4 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2] 2 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl
    · norm_num at hJ
  have mem2 : ((((1)*b)+(-1))+((-2)*a)) % 32 ∈ [20] := Adynatos.QuadraticIdentity.restrict 32
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.lit (2)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (4)) (.var 1))) (.lit (-1))) (.add (.add (.mul (.lit (1)) (.var 1)) (.lit (-1))) (.mul (.lit (-2)) (.var 0))) [20] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have grp2 : ((((1)*b)+(-1))+((-2)*a)) % 32 = 20 := by
    generalize ((((1)*b)+(-1))+((-2)*a)) % 32 = r at mem2 ⊢
    revert r; decide +kernel
  obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 4 (by omega) iden
    (Adynatos.QuadraticIdentity.symbols 8 [3, 5] (by decide) (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
  exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2] 8 (by norm_num) (by norm_num)
    (by norm_num)) hU hV
theorem AdynatosStep35 : ∀ a b : ℤ, ((2)*a*a*a*a + (1)*a*b*b + (1)*b*b*b + (-1)*b + (1) : ℤ) = 0 → False := by
  intro a b eq
  have iden : ((((((1)*b)*b)+((-2)*b))+(1))+(((1)*a)*a)) * (((((((((((((-8)+((-4)*a))+((((8)*a)*a)*a))+(((((-8)*a)*a)*a)*a))+(((20)*a)*a))+((4)*b))+(((12)*a)*b))+((((16)*a)*a)*b))+((((((-8)*a)*a)*a)*a)*a))+((((((-8)*a)*a)*a)*a)*b))+(((8)*b)*b))+((((8)*a)*b)*b))+(((((-4)*a)*a)*b)*b)) = (((((1)+((-2)*a))+(((-7)*a)*a))+((((-2)*a)*a)*a))+(((((4)*a)*a)*a)*a)) ^ 2 + (3) * ((((1)+((2)*a))+(((-1)*a)*a))+((((-2)*a)*a)*a)) ^ 2 := by
    linear_combination ((-12) + (-12)*a + (16)*a*a + (4)*a*a*a + (-8)*a*a*a*a + (8)*b + (8)*a*b + (-4)*a*a*b) * eq
  have bez : (6 : ℤ) = (((9)+((-2)*a))+(((-8)*a)*a)) * (((((1)+((-2)*a))+(((-7)*a)*a))+((((-2)*a)*a)*a))+(((((4)*a)*a)*a)*a)) + ((((-3)+((26)*a))+(((12)*a)*a))+((((-16)*a)*a)*a)) * ((((1)+((2)*a))+(((-1)*a)*a))+((((-2)*a)*a)*a)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(3)) p = -1 → (p : ℤ) ∣ ((((((1)*b)*b)+((-2)*b))+(1))+(((1)*a)*a)) →
      (p : ℤ) ∣ (((((((((((((-8)+((-4)*a))+((((8)*a)*a)*a))+(((((-8)*a)*a)*a)*a))+(((20)*a)*a))+((4)*b))+(((12)*a)*b))+((((16)*a)*a)*b))+((((((-8)*a)*a)*a)*a)*a))+((((((-8)*a)*a)*a)*a)*b))+(((8)*b)*b))+((((8)*a)*b)*b))+(((((-4)*a)*a)*b)*b)) → (p : ℤ) ∣ (((((1)+((-2)*a))+(((-7)*a)*a))+((((-2)*a)*a)*a))+(((((4)*a)*a)*a)*a)) → (p : ℤ) ∣ ((((1)+((2)*a))+(((-1)*a)*a))+((((-2)*a)*a)*a)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 6 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 3] 1 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · norm_num at hJ
    · norm_num at hJ
  have mem2 : ((((((1)*b)*b)+((-2)*b))+(1))+(((1)*a)*a)) % 4 ∈ [1] := Adynatos.QuadraticIdentity.restrict 4
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (-1)) (.var 1))) (.lit (1))) (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (-2)) (.var 1))) (.lit (1))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) [1] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have mem3 : ((((((1)*b)*b)+((-2)*b))+(1))+(((1)*a)*a)) % 3 ∈ [2] := Adynatos.QuadraticIdentity.restrict 3
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (-1)) (.var 1))) (.lit (1))) (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (-2)) (.var 1))) (.lit (1))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) [2] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have nonneg : 0 ≤ ((((((1)*b)*b)+((-2)*b))+(1))+(((1)*a)*a)) := by nlinarith [sq_nonneg (2*1*b + ((-2))), sq_nonneg (2*4*a + (0))]
  have pos : 0 < ((((((1)*b)*b)+((-2)*b))+(1))+(((1)*a)*a)) := Adynatos.QuadraticIdentity.left_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) nonneg
  have grp2 : ((((((1)*b)*b)+((-2)*b))+(1))+(((1)*a)*a)) % 4 = 1 := by
    generalize ((((((1)*b)*b)+((-2)*b))+(1))+(((1)*a)*a)) % 4 = r at mem2 ⊢
    revert r; decide +kernel
  have grp3 : ((((((1)*b)*b)+((-2)*b))+(1))+(((1)*a)*a)) % 3 = 2 := by
    generalize ((((((1)*b)*b)+((-2)*b))+(1))+(((1)*a)*a)) % 3 = r at mem3 ⊢
    revert r; decide +kernel
  obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
    (Adynatos.QuadraticIdentity.symbols 12 [5] (by decide) (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
  exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
    (by norm_num)) hU hV
theorem AdynatosStep36 : ∀ a b : ℤ, ((8)*a*a*a*a + (8)*a + (1)*b*b*b + (-2)*b + (8) : ℤ) = 0 → False := by
  intro a b eq
  have iden : (((1)*b)+(-1)) * (((2)+((-2)*b))+(((-2)*b)*b)) = ((-4)+(((-4)*a)*a)) ^ 2 + (-2) * ((-1)+((4)*a)) ^ 2 := by
    linear_combination ((-2)) * eq
  have bez : (17 : ℤ) = (-4) * ((-4)+(((-4)*a)*a)) + ((-1)+((-4)*a)) * ((-1)+((4)*a)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(-2)) p = -1 → (p : ℤ) ∣ (((1)*b)+(-1)) →
      (p : ℤ) ∣ (((2)+((-2)*b))+(((-2)*b)*b)) → (p : ℤ) ∣ ((-4)+(((-4)*a)*a)) → (p : ℤ) ∣ ((-1)+((4)*a)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 17 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [17] 1 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl
    · norm_num at hJ
  have mem2 : (((1)*b)+(-1)) % 16 ∈ [3, 11] := Adynatos.QuadraticIdentity.restrict 16
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (8)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.lit (8)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (-2)) (.var 1))) (.lit (8))) (.add (.mul (.lit (1)) (.var 1)) (.lit (-1))) [3, 11] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have grp2 : (((1)*b)+(-1)) % 8 = 3 := by
    rw [← Int.emod_emod_of_dvd (((1)*b)+(-1)) (by norm_num : (8:ℤ) ∣ 16)]
    generalize (((1)*b)+(-1)) % 16 = r at mem2 ⊢
    revert r; decide +kernel
  obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
    (Adynatos.QuadraticIdentity.symbols 8 [3, 5] (by decide) (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
  exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2] 8 (by norm_num) (by norm_num)
    (by norm_num)) hU hV
theorem AdynatosStep37 : ∀ a b : ℤ, ((1)*a*a*a*a + (1)*a + (8)*b*b*b + (-1)*b + (1) : ℤ) = 0 → False := by
  intro a b eq
  exact AdynatosStep36 ((1)*a) ((4)*b) (by linear_combination (8) * eq)
theorem AdynatosStep38 : ∀ a b : ℤ, ((4)*a*a*a*a + (4)*a + (1)*b*b*b + (6)*b + (4) : ℤ) = 0 → False := by
  intro a b eq
  have iden : (((1)*b)+((2)*a)) * ((((-6)+(((-4)*a)*a))+(((2)*a)*b))+(((-1)*b)*b)) = (((-2)+((2)*a))+(((-2)*a)*a)) ^ 2 + (-3) * ((2)*a) ^ 2 := by
    linear_combination ((-1)) * eq
  have bez : (2 : ℤ) = (-1) * (((-2)+((2)*a))+(((-2)*a)*a)) + ((1)+((-1)*a)) * ((2)*a) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(-3)) p = -1 → (p : ℤ) ∣ (((1)*b)+((2)*a)) →
      (p : ℤ) ∣ ((((-6)+(((-4)*a)*a))+(((2)*a)*b))+(((-1)*b)*b)) → (p : ℤ) ∣ (((-2)+((2)*a))+(((-2)*a)*a)) → (p : ℤ) ∣ ((2)*a) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 2 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2] 1 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl
    · norm_num at hJ
  have mem2 : (((1)*b)+((2)*a)) % 32 ∈ [4, 6, 20, 22] := Adynatos.QuadraticIdentity.restrict 32
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (4)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.lit (4)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (6)) (.var 1))) (.lit (4))) (.add (.mul (.lit (1)) (.var 1)) (.mul (.lit (2)) (.var 0))) [4, 6, 20, 22] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have mem3 : (((1)*b)+((2)*a)) % 9 ∈ [2, 5, 8] := Adynatos.QuadraticIdentity.restrict 9
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (4)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.lit (4)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (6)) (.var 1))) (.lit (4))) (.add (.mul (.lit (1)) (.var 1)) (.mul (.lit (2)) (.var 0))) [2, 5, 8] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have grp2 : (((1)*b)+((2)*a)) % 8 = 6 ∨ (((1)*b)+((2)*a)) % 16 = 4 := by
    rw [← Int.emod_emod_of_dvd (((1)*b)+((2)*a)) (by norm_num : (8:ℤ) ∣ 32), ← Int.emod_emod_of_dvd (((1)*b)+((2)*a)) (by norm_num : (16:ℤ) ∣ 32)]
    generalize (((1)*b)+((2)*a)) % 32 = r at mem2 ⊢
    revert r; decide +kernel
  have grp3 : (((1)*b)+((2)*a)) % 3 = 2 := by
    rw [← Int.emod_emod_of_dvd (((1)*b)+((2)*a)) (by norm_num : (3:ℤ) ∣ 9)]
    generalize (((1)*b)+((2)*a)) % 9 = r at mem3 ⊢
    revert r; decide +kernel
  rcases grp2 with g2 | g2
  · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 2 (by omega) iden
      (Adynatos.QuadraticIdentity.symbols 12 [5, 7] (by decide) (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
  · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 4 (by omega) iden
      (Adynatos.QuadraticIdentity.symbols 12 [5, 7] (by decide) (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
    exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
      (by norm_num)) hU hV
theorem AdynatosStep39 : ∀ a b : ℤ, ((1)*a*a*a*a + (1)*a + (2)*b*b*b + (3)*b + (1) : ℤ) = 0 → False := by
  intro a b eq
  exact AdynatosStep38 ((1)*a) ((2)*b) (by linear_combination (4) * eq)
theorem AdynatosStep40 : ∀ a b : ℤ, ((4)*a*a*a*a + (-2)*a*b + (-4)*a + (-1)*b*b*b + (-2)*b + (4) : ℤ) = 0 → False := by
  intro a b eq
  have iden : (((3)*b)+(4)) * ((((102)+((54)*a))+((-36)*b))+(((27)*b)*b)) = ((-27)+(((18)*a)*a)) ^ 2 + (3) * ((1)+((-18)*a)) ^ 2 := by
    linear_combination ((-81)) * eq
  have bez : (485 : ℤ) = (-18) * ((-27)+(((18)*a)*a)) + ((-1)+((-18)*a)) * ((1)+((-18)*a)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(3)) p = -1 → (p : ℤ) ∣ (((3)*b)+(4)) →
      (p : ℤ) ∣ ((((102)+((54)*a))+((-36)*b))+(((27)*b)*b)) → (p : ℤ) ∣ ((-27)+(((18)*a)*a)) → (p : ℤ) ∣ ((1)+((-18)*a)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 485 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [5, 97] 1 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact Adynatos.QuadraticIdentity.exclude 5 (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (4)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (-2)) (.var 0)) (.var 1))) (.mul (.lit (-4)) (.var 0))) (.mul (.mul (.mul (.lit (-1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (-2)) (.var 1))) (.lit (4))) [(.add (.lit (-27)) (.mul (.mul (.lit (18)) (.var 0)) (.var 0))), (.add (.lit (1)) (.mul (.lit (-18)) (.var 0)))] [(.add (.mul (.lit (3)) (.var 1)) (.lit (4))), (.add (.add (.add (.lit (102)) (.mul (.lit (54)) (.var 0))) (.mul (.lit (-36)) (.var 1))) (.mul (.mul (.lit (27)) (.var 1)) (.var 1)))] a b
        (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
    · norm_num at hJ
  have mem2 : (((3)*b)+(4)) % 8 ∈ [2, 6] := Adynatos.QuadraticIdentity.restrict 8
    (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (4)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (-2)) (.var 0)) (.var 1))) (.mul (.lit (-4)) (.var 0))) (.mul (.mul (.mul (.lit (-1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (-2)) (.var 1))) (.lit (4))) (.add (.mul (.lit (3)) (.var 1)) (.lit (4))) [2, 6] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have mem3 : (((3)*b)+(4)) % 3 ∈ [1] := Adynatos.QuadraticIdentity.restrict 3
    (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (4)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (-2)) (.var 0)) (.var 1))) (.mul (.lit (-4)) (.var 0))) (.mul (.mul (.mul (.lit (-1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (-2)) (.var 1))) (.lit (4))) (.add (.mul (.lit (3)) (.var 1)) (.lit (4))) [1] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have region : 0 ≤ (1080) + (648)*a ∨ 0 < (464) + (-768)*a + (528)*a*a + (32)*a*a*a + (864)*a*a*a*a + (-864)*a*a*a*a*a + (432)*a*a*a*a*a*a*a*a := by
    rcases (show a ≤ -1 ∨ 1 ≤ a ∨ a = 0 by omega) with h | h | h
    · right
      obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ a = (-1) - u :=
        ⟨(-1) - a, by omega, by omega⟩
      have e : 0 < ((3888) + (12960)*u + (26352)*u^2 + (36256)*u^3 + (35424)*u^4 + (25056)*u^5 + (12096)*u^6 + (3456)*u^7 + (432)*u^8) := by positivity
      exact e.trans_eq (by ring)
    · right
      obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ a = (1) + u :=
        ⟨a - (1), by omega, by omega⟩
      have e : 0 < ((688) + (2976)*u + (9264)*u^2 + (19040)*u^3 + (26784)*u^4 + (23328)*u^5 + (12096)*u^6 + (3456)*u^7 + (432)*u^8) := by positivity
      exact e.trans_eq (by ring)
    · subst h; right; norm_num
  have key : ((2) + (2)*a + (3)*b*b) ^ 2 * ((8) + (8)*a + (3)*b*b) = (464) + (-768)*a + (528)*a*a + (32)*a*a*a + (864)*a*a*a*a + (-864)*a*a*a*a*a + (432)*a*a*a*a*a*a*a*a := by
    linear_combination ((-108) + (108)*a + (-108)*a*a*a*a + (-54)*b + (-54)*a*b + (-27)*b*b*b) * eq
  have hT : 0 ≤ ((((102)+((54)*a))+((-36)*b))+(((27)*b)*b)) := by
    rcases region with hG | hD
    · linarith only [sq_nonneg (2*9*b + ((-12))), hG]
    · linarith only [sq_nonneg (3*b + ((-8))), Adynatos.QuadraticIdentity.disc_nonneg key hD]
  have pos : 0 < (((3)*b)+(4)) := Adynatos.QuadraticIdentity.right_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) hT
  have grp2 : (((3)*b)+(4)) % 8 = 2 ∨ (((3)*b)+(4)) % 8 = 6 := by
    generalize (((3)*b)+(4)) % 8 = r at mem2 ⊢
    revert r; decide +kernel
  have grp3 : (((3)*b)+(4)) % 3 = 1 := by
    generalize (((3)*b)+(4)) % 3 = r at mem3 ⊢
    revert r; decide +kernel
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
theorem AdynatosStep41 : ∀ a b : ℤ, ((1)*a*a*a*a + (1)*a*b + (-1)*a + (2)*b*b*b + (1)*b + (1) : ℤ) = 0 → False := by
  intro a b eq
  exact AdynatosStep40 ((1)*a) ((-2)*b) (by linear_combination (4) * eq)
theorem AdynatosStep42 : ∀ a b : ℤ, ((4)*a*a*a*a + (2)*a*b + (-8)*a + (1)*b*b*b + (-4) : ℤ) = 0 → False := by
  intro a b eq
  have iden : (((((1)*b)+(-2))+((-4)*a))+(((-5)*a)*a)) * (((((((((-20)+((-90)*a))+(((-180)*a)*a))+((((-200)*a)*a)*a))+(((((-125)*a)*a)*a)*a))+((-10)*b))+(((-20)*a)*b))+((((-25)*a)*a)*b))+(((-5)*b)*b)) = ((((-5)+((-25)*a))+(((-30)*a)*a))+((((-25)*a)*a)*a)) ^ 2 + (-5) * (((1)+((3)*a))+(((6)*a)*a)) ^ 2 := by
    linear_combination ((-5)) * eq
  have bez : (695 : ℤ) = ((171)+((522)*a)) * ((((-5)+((-25)*a))+(((-30)*a)*a))+((((-25)*a)*a)*a)) + (((1550)+((2235)*a))+(((2175)*a)*a)) * (((1)+((3)*a))+(((6)*a)*a)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(-5)) p = -1 → (p : ℤ) ∣ (((((1)*b)+(-2))+((-4)*a))+(((-5)*a)*a)) →
      (p : ℤ) ∣ (((((((((-20)+((-90)*a))+(((-180)*a)*a))+((((-200)*a)*a)*a))+(((((-125)*a)*a)*a)*a))+((-10)*b))+(((-20)*a)*b))+((((-25)*a)*a)*b))+(((-5)*b)*b)) → (p : ℤ) ∣ ((((-5)+((-25)*a))+(((-30)*a)*a))+((((-25)*a)*a)*a)) → (p : ℤ) ∣ (((1)+((3)*a))+(((6)*a)*a)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 695 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [5, 139] 1 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · norm_num at hJ
    · norm_num at hJ
  have mem2 : (((((1)*b)+(-2))+((-4)*a))+(((-5)*a)*a)) % 8 ∈ [1, 5] := Adynatos.QuadraticIdentity.restrict 8
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (4)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (2)) (.var 0)) (.var 1))) (.mul (.lit (-8)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.lit (-4))) (.add (.add (.add (.mul (.lit (1)) (.var 1)) (.lit (-2))) (.mul (.lit (-4)) (.var 0))) (.mul (.mul (.lit (-5)) (.var 0)) (.var 0))) [1, 5] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have mem5 : (((((1)*b)+(-2))+((-4)*a))+(((-5)*a)*a)) % 25 ∈ [2, 7, 12, 17, 22] := Adynatos.QuadraticIdentity.restrict 25
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (4)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (2)) (.var 0)) (.var 1))) (.mul (.lit (-8)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.lit (-4))) (.add (.add (.add (.mul (.lit (1)) (.var 1)) (.lit (-2))) (.mul (.lit (-4)) (.var 0))) (.mul (.mul (.lit (-5)) (.var 0)) (.var 0))) [2, 7, 12, 17, 22] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have grp2 : (((((1)*b)+(-2))+((-4)*a))+(((-5)*a)*a)) % 4 = 1 := by
    rw [← Int.emod_emod_of_dvd (((((1)*b)+(-2))+((-4)*a))+(((-5)*a)*a)) (by norm_num : (4:ℤ) ∣ 8)]
    generalize (((((1)*b)+(-2))+((-4)*a))+(((-5)*a)*a)) % 8 = r at mem2 ⊢
    revert r; decide +kernel
  have grp5 : (((((1)*b)+(-2))+((-4)*a))+(((-5)*a)*a)) % 5 = 2 := by
    rw [← Int.emod_emod_of_dvd (((((1)*b)+(-2))+((-4)*a))+(((-5)*a)*a)) (by norm_num : (5:ℤ) ∣ 25)]
    generalize (((((1)*b)+(-2))+((-4)*a))+(((-5)*a)*a)) % 25 = r at mem5 ⊢
    revert r; decide +kernel
  obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
    (Adynatos.QuadraticIdentity.symbols 20 [3, 17] (by decide) (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
  exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 5] 8 (by norm_num) (by norm_num)
    (by norm_num)) hU hV
theorem AdynatosStep43 : ∀ a b : ℤ, ((1)*a*a*a*a + (1)*a*b + (-2)*a + (2)*b*b*b + (-1) : ℤ) = 0 → False := by
  intro a b eq
  exact AdynatosStep42 ((1)*a) ((2)*b) (by linear_combination (4) * eq)
theorem AdynatosStep44 : ∀ a b : ℤ, ((9)*a*a*a*a + (3)*a*b + (-9)*a + (1)*b*b*b + (-9) : ℤ) = 0 → False := by
  intro a b eq
  have iden : (((((3)*b)+(-8))+((-4)*a))+(((1)*a)*a)) * ((((((((256)+((364)*a))+((((-32)*a)*a)*a))+(((((4)*a)*a)*a)*a))+((96)*b))+(((48)*a)*b))+((((-12)*a)*a)*b))+(((36)*b)*b)) = ((((-157)+((-234)*a))+(((-12)*a)*a))+((((2)*a)*a)*a)) ^ 2 + (-21) * (((-35)+((-52)*a))+(((-2)*a)*a)) ^ 2 := by
    linear_combination ((108)) * eq
  have bez : (12177 : ℤ) = ((-7846)+((-310)*a)) * ((((-157)+((-234)*a))+(((-12)*a)*a))+((((2)*a)*a)*a)) + (((34847)+((2074)*a))+(((-310)*a)*a)) * (((-35)+((-52)*a))+(((-2)*a)*a)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(-21)) p = -1 → (p : ℤ) ∣ (((((3)*b)+(-8))+((-4)*a))+(((1)*a)*a)) →
      (p : ℤ) ∣ ((((((((256)+((364)*a))+((((-32)*a)*a)*a))+(((((4)*a)*a)*a)*a))+((96)*b))+(((48)*a)*b))+((((-12)*a)*a)*b))+(((36)*b)*b)) → (p : ℤ) ∣ ((((-157)+((-234)*a))+(((-12)*a)*a))+((((2)*a)*a)*a)) → (p : ℤ) ∣ (((-35)+((-52)*a))+(((-2)*a)*a)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 12177 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [3, 11, 41] 3 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · norm_num at hJ
    · exact Adynatos.QuadraticIdentity.exclude 11 (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (9)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (3)) (.var 0)) (.var 1))) (.mul (.lit (-9)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.lit (-9))) [(.add (.add (.add (.lit (-157)) (.mul (.lit (-234)) (.var 0))) (.mul (.mul (.lit (-12)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0))), (.add (.add (.lit (-35)) (.mul (.lit (-52)) (.var 0))) (.mul (.mul (.lit (-2)) (.var 0)) (.var 0)))] [(.add (.add (.add (.mul (.lit (3)) (.var 1)) (.lit (-8))) (.mul (.lit (-4)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.add (.lit (256)) (.mul (.lit (364)) (.var 0))) (.mul (.mul (.mul (.lit (-32)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (4)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (96)) (.var 1))) (.mul (.mul (.lit (48)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (-12)) (.var 0)) (.var 0)) (.var 1))) (.mul (.mul (.lit (36)) (.var 1)) (.var 1)))] a b
        (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
    · norm_num at hJ
  have mem2 : (((((3)*b)+(-8))+((-4)*a))+(((1)*a)*a)) % 4 ∈ [3] := Adynatos.QuadraticIdentity.restrict 4
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (9)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (3)) (.var 0)) (.var 1))) (.mul (.lit (-9)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.lit (-9))) (.add (.add (.add (.mul (.lit (3)) (.var 1)) (.lit (-8))) (.mul (.lit (-4)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) [3] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have mem3 : (((((3)*b)+(-8))+((-4)*a))+(((1)*a)*a)) % 9 ∈ [1, 4, 6, 7] := Adynatos.QuadraticIdentity.restrict 9
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (9)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (3)) (.var 0)) (.var 1))) (.mul (.lit (-9)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.lit (-9))) (.add (.add (.add (.mul (.lit (3)) (.var 1)) (.lit (-8))) (.mul (.lit (-4)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) [1, 4, 6, 7] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have mem7 : (((((3)*b)+(-8))+((-4)*a))+(((1)*a)*a)) % 49 ∈ [3, 5, 10, 12, 17, 19, 24, 26, 31, 33, 38, 40, 45, 47] := Adynatos.QuadraticIdentity.restrict 49
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (9)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (3)) (.var 0)) (.var 1))) (.mul (.lit (-9)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.lit (-9))) (.add (.add (.add (.mul (.lit (3)) (.var 1)) (.lit (-8))) (.mul (.lit (-4)) (.var 0))) (.mul (.mul (.lit (1)) (.var 0)) (.var 0))) [3, 5, 10, 12, 17, 19, 24, 26, 31, 33, 38, 40, 45, 47] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have grp2 : (((((3)*b)+(-8))+((-4)*a))+(((1)*a)*a)) % 4 = 3 := by
    generalize (((((3)*b)+(-8))+((-4)*a))+(((1)*a)*a)) % 4 = r at mem2 ⊢
    revert r; decide +kernel
  have grp3 : (((((3)*b)+(-8))+((-4)*a))+(((1)*a)*a)) % 3 = 1 ∨ (((((3)*b)+(-8))+((-4)*a))+(((1)*a)*a)) % 9 = 6 := by
    rw [← Int.emod_emod_of_dvd (((((3)*b)+(-8))+((-4)*a))+(((1)*a)*a)) (by norm_num : (3:ℤ) ∣ 9)]
    generalize (((((3)*b)+(-8))+((-4)*a))+(((1)*a)*a)) % 9 = r at mem3 ⊢
    revert r; decide +kernel
  have grp7 : (((((3)*b)+(-8))+((-4)*a))+(((1)*a)*a)) % 7 = 3 ∨ (((((3)*b)+(-8))+((-4)*a))+(((1)*a)*a)) % 7 = 5 := by
    rw [← Int.emod_emod_of_dvd (((((3)*b)+(-8))+((-4)*a))+(((1)*a)*a)) (by norm_num : (7:ℤ) ∣ 49)]
    generalize (((((3)*b)+(-8))+((-4)*a))+(((1)*a)*a)) % 49 = r at mem7 ⊢
    revert r; decide +kernel
  rcases grp3 with g3 | g3
  · rcases grp7 with g7 | g7
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 84 [31, 53] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3, 7] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 84 [19, 65] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3, 7] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
  · rcases grp7 with g7 | g7
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 3 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 84 [29, 55] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3, 7] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 3 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 84 [31, 53] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3, 7] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
theorem AdynatosStep45 : ∀ a b : ℤ, ((1)*a*a*a*a + (1)*a*b + (-1)*a + (3)*b*b*b + (-1) : ℤ) = 0 → False := by
  intro a b eq
  exact AdynatosStep44 ((1)*a) ((3)*b) (by linear_combination (9) * eq)
theorem AdynatosStep46 : ∀ a b : ℤ, ((9)*a*a*a*a + (9)*a + (-1)*b*b*b + (-6)*b + (9) : ℤ) = 0 → False := by
  intro a b eq
  have iden : ((((1)*b)+((3)*a))+(((3)*a)*a)) * (((((((72)+(((108)*a)*a))+((((216)*a)*a)*a))+(((((108)*a)*a)*a)*a))+(((-36)*a)*b))+((((-36)*a)*a)*b))+(((12)*b)*b)) = ((((9)*a)+(((27)*a)*a))+((((18)*a)*a)*a)) ^ 2 + (3) * (((-6)+((-9)*a))+(((3)*a)*a)) ^ 2 := by
    linear_combination ((-12)) * eq
  have bez : (18 : ℤ) = ((57)+((-16)*a)) * ((((9)*a)+(((27)*a)*a))+((((18)*a)*a)*a)) + (((-3)+((90)*a))+(((96)*a)*a)) * (((-6)+((-9)*a))+(((3)*a)*a)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(3)) p = -1 → (p : ℤ) ∣ ((((1)*b)+((3)*a))+(((3)*a)*a)) →
      (p : ℤ) ∣ (((((((72)+(((108)*a)*a))+((((216)*a)*a)*a))+(((((108)*a)*a)*a)*a))+(((-36)*a)*b))+((((-36)*a)*a)*b))+(((12)*b)*b)) → (p : ℤ) ∣ ((((9)*a)+(((27)*a)*a))+((((18)*a)*a)*a)) → (p : ℤ) ∣ (((-6)+((-9)*a))+(((3)*a)*a)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 18 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 3] 2 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · norm_num at hJ
    · norm_num at hJ
  have mem2 : ((((1)*b)+((3)*a))+(((3)*a)*a)) % 4 ∈ [3] := Adynatos.QuadraticIdentity.restrict 4
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (9)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.lit (9)) (.var 0))) (.mul (.mul (.mul (.lit (-1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (-6)) (.var 1))) (.lit (9))) (.add (.add (.mul (.lit (1)) (.var 1)) (.mul (.lit (3)) (.var 0))) (.mul (.mul (.lit (3)) (.var 0)) (.var 0))) [3] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have mem3 : ((((1)*b)+((3)*a))+(((3)*a)*a)) % 27 ∈ [6, 15, 24] := Adynatos.QuadraticIdentity.restrict 27
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (9)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.lit (9)) (.var 0))) (.mul (.mul (.mul (.lit (-1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (-6)) (.var 1))) (.lit (9))) (.add (.add (.mul (.lit (1)) (.var 1)) (.mul (.lit (3)) (.var 0))) (.mul (.mul (.lit (3)) (.var 0)) (.var 0))) [6, 15, 24] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have hT : 0 ≤ (((((((72)+(((108)*a)*a))+((((216)*a)*a)*a))+(((((108)*a)*a)*a)*a))+(((-36)*a)*b))+((((-36)*a)*a)*b))+(((12)*b)*b)) := by
    rcases (show a ≤ -1 ∨ 0 ≤ a by omega) with h | h
    · have hG : 0 ≤ (24) + (27)*a*a + (54)*a*a*a + (27)*a*a*a*a := by
        obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ a = (-1) - u :=
          ⟨(-1) - a, by omega, by omega⟩
        have e : 0 ≤ ((24) + (27)*u^2 + (54)*u^3 + (27)*u^4) := by positivity
        exact e.trans_eq (by ring)
      nlinarith [sq_nonneg (2*1*b + ((-3)*a + (-3)*a*a)), hG]
    · have hG : 0 ≤ (24) + (27)*a*a + (54)*a*a*a + (27)*a*a*a*a := by
        obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ a = (0) + u :=
          ⟨a - (0), by omega, by omega⟩
        have e : 0 ≤ ((24) + (27)*u^2 + (54)*u^3 + (27)*u^4) := by positivity
        exact e.trans_eq (by ring)
      nlinarith [sq_nonneg (2*1*b + ((-3)*a + (-3)*a*a)), hG]
  have pos : 0 < ((((1)*b)+((3)*a))+(((3)*a)*a)) := Adynatos.QuadraticIdentity.right_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) hT
  have grp2 : ((((1)*b)+((3)*a))+(((3)*a)*a)) % 4 = 3 := by
    generalize ((((1)*b)+((3)*a))+(((3)*a)*a)) % 4 = r at mem2 ⊢
    revert r; decide +kernel
  have grp3 : ((((1)*b)+((3)*a))+(((3)*a)*a)) % 9 = 6 := by
    rw [← Int.emod_emod_of_dvd ((((1)*b)+((3)*a))+(((3)*a)*a)) (by norm_num : (9:ℤ) ∣ 27)]
    generalize ((((1)*b)+((3)*a))+(((3)*a)*a)) % 27 = r at mem3 ⊢
    revert r; decide +kernel
  obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 3 (by omega) iden
    (Adynatos.QuadraticIdentity.symbols 12 [5] (by decide) (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
  exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
    (by norm_num)) hU hV
theorem AdynatosStep47 : ∀ a b : ℤ, ((1)*a*a*a*a + (1)*a + (3)*b*b*b + (2)*b + (1) : ℤ) = 0 → False := by
  intro a b eq
  exact AdynatosStep46 ((1)*a) ((-3)*b) (by linear_combination (9) * eq)
theorem AdynatosStep48 : ∀ a b : ℤ, ((1)*a*a*a*a + (1)*a*b + (1)*b*b*b + (4)*b + (1) : ℤ) = 0 → False := by
  intro a b eq
  have first : ((((2)*b)+(-1))+(((2)*a)*a)) % 16 ∈ [5, 7, 13, 15] → False := by
    intro mem2
    have iden : ((((2)*b)+(-1))+(((2)*a)*a)) * (((((((34)+((8)*a))+(((-8)*a)*a))+(((((8)*a)*a)*a)*a))+((4)*b))+((((-8)*a)*a)*b))+(((8)*b)*b)) = (((2)+((-2)*a))+((((4)*a)*a)*a)) ^ 2 + (-6) * ((-3)+(((2)*a)*a)) ^ 2 := by
      linear_combination ((16)) * eq
    have bez : (10 : ℤ) = ((-1)+((2)*a)) * (((2)+((-2)*a))+((((4)*a)*a)*a)) + (((-4)+((2)*a))+(((-4)*a)*a)) * ((-3)+(((2)*a)*a)) := by ring
    have last : ∀ p : ℕ, p.Prime → jacobiSym (-(-6)) p = -1 → (p : ℤ) ∣ ((((2)*b)+(-1))+(((2)*a)*a)) →
        (p : ℤ) ∣ (((((((34)+((8)*a))+(((-8)*a)*a))+(((((8)*a)*a)*a)*a))+((4)*b))+((((-8)*a)*a)*b))+(((8)*b)*b)) → (p : ℤ) ∣ (((2)+((-2)*a))+((((4)*a)*a)*a)) → (p : ℤ) ∣ ((-3)+(((2)*a)*a)) → False := by
      intro p hp hJ hH hT hU hV
      have hN : (p : ℤ) ∣ 10 := by
        rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
      have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 5] 1 (by norm_num) (by norm_num)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · norm_num at hJ
      · norm_num at hJ
    have mem3 : ((((2)*b)+(-1))+(((2)*a)*a)) % 9 ∈ [1, 4, 7] := Adynatos.QuadraticIdentity.restrict 9
      (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (4)) (.var 1))) (.lit (1))) (.add (.add (.mul (.lit (2)) (.var 1)) (.lit (-1))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))) [1, 4, 7] [a, b] (by decide)
      (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
    have grp2 : ((((2)*b)+(-1))+(((2)*a)*a)) % 8 = 5 ∨ ((((2)*b)+(-1))+(((2)*a)*a)) % 8 = 7 := by
      rw [← Int.emod_emod_of_dvd ((((2)*b)+(-1))+(((2)*a)*a)) (by norm_num : (8:ℤ) ∣ 16)]
      generalize ((((2)*b)+(-1))+(((2)*a)*a)) % 16 = r at mem2 ⊢
      revert r; decide +kernel
    have grp3 : ((((2)*b)+(-1))+(((2)*a)*a)) % 3 = 1 := by
      rw [← Int.emod_emod_of_dvd ((((2)*b)+(-1))+(((2)*a)*a)) (by norm_num : (3:ℤ) ∣ 9)]
      generalize ((((2)*b)+(-1))+(((2)*a)*a)) % 9 = r at mem3 ⊢
      revert r; decide +kernel
    rcases grp2 with g2 | g2
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 24 [11, 13] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 24 [7, 17] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 3] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
  have second : (((((((1)*b)*b)+((-2)*b))+(2))+((1)*a))+(((2)*a)*a)) % 16 ∈ [3, 7, 11, 12, 15] → False := by
    intro mem2
    have iden : (((((((1)*b)*b)+((-2)*b))+(2))+((1)*a))+(((2)*a)*a)) * ((((((((((18)+(((-8)*a)*a))+(((((2)*a)*a)*a)*a))+((4)*a))+((3)*b))+((((4)*a)*a)*b))+(((2)*a)*b))+((((((-1)*a)*a)*a)*a)*b))+(((6)*b)*b))+(((((-2)*a)*a)*b)*b)) = (((-3)+(((-2)*a)*a))+(((((1)*a)*a)*a)*a)) ^ 2 + (1) * ((-6)+((-2)*a)) ^ 2 := by
      linear_combination ((-9) + (2)*a + (8)*a*a + (-1)*a*a*a*a + (6)*b + (-2)*a*a*b) * eq
    have bez : (120 : ℤ) = (2) * (((-3)+(((-2)*a)*a))+(((((1)*a)*a)*a)*a)) + ((((-21)+((7)*a))+(((-3)*a)*a))+((((1)*a)*a)*a)) * ((-6)+((-2)*a)) := by ring
    have last : ∀ p : ℕ, p.Prime → jacobiSym (-(1)) p = -1 → (p : ℤ) ∣ (((((((1)*b)*b)+((-2)*b))+(2))+((1)*a))+(((2)*a)*a)) →
        (p : ℤ) ∣ ((((((((((18)+(((-8)*a)*a))+(((((2)*a)*a)*a)*a))+((4)*a))+((3)*b))+((((4)*a)*a)*b))+(((2)*a)*b))+((((((-1)*a)*a)*a)*a)*b))+(((6)*b)*b))+(((((-2)*a)*a)*b)*b)) → (p : ℤ) ∣ (((-3)+(((-2)*a)*a))+(((((1)*a)*a)*a)*a)) → (p : ℤ) ∣ ((-6)+((-2)*a)) → False := by
      intro p hp hJ hH hT hU hV
      have hN : (p : ℤ) ∣ 120 := by
        rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
      have hl := Adynatos.QuadraticIdentity.bounded hp hN [2, 3, 5] 3 (by norm_num) (by norm_num)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · norm_num at hJ
      · exact Adynatos.QuadraticIdentity.exclude 3 (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (4)) (.var 1))) (.lit (1))) [(.add (.add (.lit (-3)) (.mul (.mul (.lit (-2)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0))), (.add (.lit (-6)) (.mul (.lit (-2)) (.var 0)))] [(.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (-2)) (.var 1))) (.lit (2))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))), (.add (.add (.add (.add (.add (.add (.add (.add (.add (.lit (18)) (.mul (.mul (.lit (-8)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.lit (2)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.lit (4)) (.var 0))) (.mul (.lit (3)) (.var 1))) (.mul (.mul (.mul (.lit (4)) (.var 0)) (.var 0)) (.var 1))) (.mul (.mul (.lit (2)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 1))) (.mul (.mul (.lit (6)) (.var 1)) (.var 1))) (.mul (.mul (.mul (.mul (.lit (-2)) (.var 0)) (.var 0)) (.var 1)) (.var 1)))] a b
          (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩
      · norm_num at hJ
    have nonneg : 0 ≤ (((((((1)*b)*b)+((-2)*b))+(2))+((1)*a))+(((2)*a)*a)) := by nlinarith [sq_nonneg (2*1*b + ((-2))), sq_nonneg (2*8*a + (4))]
    have pos : 0 < (((((((1)*b)*b)+((-2)*b))+(2))+((1)*a))+(((2)*a)*a)) := Adynatos.QuadraticIdentity.left_pos iden (Adynatos.QuadraticIdentity.norm_pos (by norm_num) (by norm_num) bez) nonneg
    have grp2 : (((((((1)*b)*b)+((-2)*b))+(2))+((1)*a))+(((2)*a)*a)) % 4 = 3 ∨ (((((((1)*b)*b)+((-2)*b))+(2))+((1)*a))+(((2)*a)*a)) % 16 = 12 := by
      rw [← Int.emod_emod_of_dvd (((((((1)*b)*b)+((-2)*b))+(2))+((1)*a))+(((2)*a)*a)) (by norm_num : (4:ℤ) ∣ 16)]
      generalize (((((((1)*b)*b)+((-2)*b))+(2))+((1)*a))+(((2)*a)*a)) % 16 = r at mem2 ⊢
      revert r; decide +kernel
    rcases grp2 with g2 | g2
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 4 [3] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 4 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 4 [3] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
  exact (Adynatos.QuadraticIdentity.restrict_or 16 (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.lit (1)) (.var 0)) (.var 1))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.lit (4)) (.var 1))) (.lit (1))) (.add (.add (.mul (.lit (2)) (.var 1)) (.lit (-1))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0))) (.add (.add (.add (.add (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.mul (.lit (-2)) (.var 1))) (.lit (2))) (.mul (.lit (1)) (.var 0))) (.mul (.mul (.lit (2)) (.var 0)) (.var 0)))
    [5, 7, 13, 15] [3, 7, 11, 12, 15] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq).elim first second
theorem AdynatosStep49 : ∀ a b : ℤ, ((-1)*a*a*a*a + (2)*a + (1)*b*b*b + (2)*b*b + (1) : ℤ) = 0 → False := by
  intro a b eq
  have iden : (((1)*b)+((-1)*a)) * ((((((8)*a)+(((4)*a)*a))+((8)*b))+(((4)*a)*b))+(((4)*b)*b)) = (((-1)+((-1)*a))+(((2)*a)*a)) ^ 2 + (-5) * ((-1)+((-1)*a)) ^ 2 := by
    linear_combination ((4)) * eq
  have bez : (2 : ℤ) = (1) * (((-1)+((-1)*a))+(((2)*a)*a)) + ((-3)+((2)*a)) * ((-1)+((-1)*a)) := by ring
  have last : ∀ p : ℕ, p.Prime → jacobiSym (-(-5)) p = -1 → (p : ℤ) ∣ (((1)*b)+((-1)*a)) →
      (p : ℤ) ∣ ((((((8)*a)+(((4)*a)*a))+((8)*b))+(((4)*a)*b))+(((4)*b)*b)) → (p : ℤ) ∣ (((-1)+((-1)*a))+(((2)*a)*a)) → (p : ℤ) ∣ ((-1)+((-1)*a)) → False := by
    intro p hp hJ hH hT hU hV
    have hN : (p : ℤ) ∣ 2 := by
      rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
    have hl := Adynatos.QuadraticIdentity.bounded hp hN [2] 1 (by norm_num) (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl
    · norm_num at hJ
  have mem2 : (((1)*b)+((-1)*a)) % 4 ∈ [1, 3] := Adynatos.QuadraticIdentity.restrict 4
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.lit (2)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.mul (.lit (2)) (.var 1)) (.var 1))) (.lit (1))) (.add (.mul (.lit (1)) (.var 1)) (.mul (.lit (-1)) (.var 0))) [1, 3] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have mem5 : (((1)*b)+((-1)*a)) % 25 ∈ [2, 7, 10, 12, 17, 22] := Adynatos.QuadraticIdentity.restrict 25
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (-1)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.lit (2)) (.var 0))) (.mul (.mul (.mul (.lit (1)) (.var 1)) (.var 1)) (.var 1))) (.mul (.mul (.lit (2)) (.var 1)) (.var 1))) (.lit (1))) (.add (.mul (.lit (1)) (.var 1)) (.mul (.lit (-1)) (.var 0))) [2, 7, 10, 12, 17, 22] [a, b] (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq
  have grp2 : (((1)*b)+((-1)*a)) % 4 = 1 ∨ (((1)*b)+((-1)*a)) % 4 = 3 := by
    generalize (((1)*b)+((-1)*a)) % 4 = r at mem2 ⊢
    revert r; decide +kernel
  have grp5 : (((1)*b)+((-1)*a)) % 5 = 2 ∨ (((1)*b)+((-1)*a)) % 25 = 10 := by
    rw [← Int.emod_emod_of_dvd (((1)*b)+((-1)*a)) (by norm_num : (5:ℤ) ∣ 25)]
    generalize (((1)*b)+((-1)*a)) % 25 = r at mem5 ⊢
    revert r; decide +kernel
  rcases grp2 with g2 | g2
  · rcases grp5 with g5 | g5
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 20 [3, 17] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 5] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 5 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 20 [3, 17] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 5] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
  · rcases grp5 with g5 | g5
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 1 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 20 [7, 13] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 5] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
    · obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := Adynatos.QuadraticIdentity.witness 5 (by omega) iden
        (Adynatos.QuadraticIdentity.symbols 20 [7, 13] (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by norm_num))
      exact last p hp hJ hH (Adynatos.QuadraticIdentity.strip hp hJ hT [2, 5] 8 (by norm_num) (by norm_num)
        (by norm_num)) hU hV
