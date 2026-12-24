import Targets
import Steps
import AdynatosRules
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option linter.unusedVariables false

theorem AdynatosClaim_r1c1 : ∀ v0 v1 : ℤ, (((v1 ^ 3) - v1) = (((v0 ^ 4) + ((2 : ℤ) * v0)) - (2 : ℤ))) → False :=
  by adynatos 3 using AdynatosStep0 1 0
#print axioms AdynatosClaim_r1c1

theorem AdynatosClaim_r2c1 : ∀ v0 v1 : ℤ, (((v1 ^ 3) + v1) = (((v0 ^ 4) + v0) + (4 : ℤ))) → False :=
  by adynatos 3 using AdynatosStep1 1 0
#print axioms AdynatosClaim_r2c1

theorem AdynatosClaim_r3c1 : ∀ v0 v1 : ℤ, (((v1 ^ 3) + (v0 * v1)) = ((v0 ^ 4) + (4 : ℤ))) → False :=
  by adynatos 3 using AdynatosStep2 1 0
#print axioms AdynatosClaim_r3c1

theorem AdynatosClaim_r5c1 : ∀ v0 v1 : ℤ, ((((v1 ^ 3) + (v1 ^ 2)) + (v0 * v1)) = ((v0 ^ 4) + (1 : ℤ))) → False :=
  by adynatos 3 using AdynatosStep3 1 0
#print axioms AdynatosClaim_r5c1

theorem AdynatosClaim_r6c1 : ∀ v0 v1 : ℤ, (((v1 ^ 3) + (v0 * v1)) = (((v0 ^ 4) + v0) + (3 : ℤ))) → False :=
  by adynatos 3 using AdynatosStep4 1 0
#print axioms AdynatosClaim_r6c1

theorem AdynatosClaim_r7c1 : ∀ v0 v1 : ℤ, (((v1 ^ 3) + (v0 * v1)) = (((v0 ^ 4) - v0) - (3 : ℤ))) → False :=
  by adynatos 3 using AdynatosStep5 1 0
#print axioms AdynatosClaim_r7c1

theorem AdynatosClaim_r8c1 : ∀ v0 v1 : ℤ, (((v1 ^ 3) + (v0 * v1)) = (((v0 ^ 4) + v0) - (3 : ℤ))) → False :=
  by adynatos 3 using AdynatosStep6 1 0
#print axioms AdynatosClaim_r8c1

theorem AdynatosClaim_r9c1 : ∀ v0 v1 : ℤ, ((((v1 ^ 3) + (v0 * v1)) + v1) = (((v0 ^ 4) - v0) + (1 : ℤ))) → False :=
  by adynatos 3 using AdynatosStep7 1 0
#print axioms AdynatosClaim_r9c1

theorem AdynatosClaim_r10c1 : ∀ v0 v1 : ℤ, (((v1 ^ 3) + (v1 ^ 2)) = (((v0 ^ 4) + v0) + (4 : ℤ))) → False :=
  by adynatos 3 using AdynatosStep8 1 0
#print axioms AdynatosClaim_r10c1

theorem AdynatosClaim_r1c2 : ∀ v0 v1 : ℤ, (((v1 ^ 3) - (v1 ^ 2)) = (((v0 ^ 4) + ((2 : ℤ) * v0)) + (2 : ℤ))) → False :=
  by adynatos 3 using AdynatosStep9 1 0
#print axioms AdynatosClaim_r1c2

theorem AdynatosClaim_r2c2 : ∀ v0 v1 : ℤ, (((v1 ^ 3) + (v1 ^ 2)) = (((v0 ^ 4) + ((2 : ℤ) * v0)) - (2 : ℤ))) → False :=
  by adynatos 3 using AdynatosStep10 1 0
#print axioms AdynatosClaim_r2c2

theorem AdynatosClaim_r3c2 : ∀ v0 v1 : ℤ, ((((v1 ^ 3) - (v1 ^ 2)) + (v0 * v1)) = ((v0 ^ 4) + (2 : ℤ))) → False :=
  by adynatos 3 using AdynatosStep11 1 0
#print axioms AdynatosClaim_r3c2

theorem AdynatosClaim_r4c2 : ∀ v0 v1 : ℤ, (((v1 ^ 3) + v1) = (((v0 ^ 4) + v0) + (6 : ℤ))) → False :=
  by adynatos 3 using AdynatosStep12 1 0
#print axioms AdynatosClaim_r4c2

theorem AdynatosClaim_r5c2 : ∀ v0 v1 : ℤ, (((v1 ^ 3) + v1) = (((v0 ^ 4) + v0) - (6 : ℤ))) → False :=
  by adynatos 3 using AdynatosStep13 1 0
#print axioms AdynatosClaim_r5c2

theorem AdynatosClaim_r7c2 : ∀ v0 v1 : ℤ, (((v1 ^ 3) + v1) = (((v0 ^ 4) + ((2 : ℤ) * v0)) + (4 : ℤ))) → False :=
  by adynatos 3 using AdynatosStep14 1 0
#print axioms AdynatosClaim_r7c2

theorem AdynatosClaim_r2c3 : ∀ v0 v1 : ℤ, (((v1 ^ 3) + (v0 * v1)) = (((v0 ^ 4) + v0) + (4 : ℤ))) → False :=
  by adynatos 3 using AdynatosStep15 1 0
#print axioms AdynatosClaim_r2c3

theorem AdynatosClaim_r3c3 : ∀ v0 v1 : ℤ, (((v1 ^ 3) + (v0 * v1)) = (((v0 ^ 4) - v0) - (4 : ℤ))) → False :=
  by adynatos 3 using AdynatosStep16 1 0
#print axioms AdynatosClaim_r3c3

theorem AdynatosClaim_r6c3 : ∀ v0 v1 : ℤ, ((((v1 ^ 3) + (v1 ^ 2)) + v1) = (((v0 ^ 4) + v0) + (2 : ℤ))) → False :=
  by adynatos 3 using AdynatosStep17 1 0
#print axioms AdynatosClaim_r6c3

theorem AdynatosClaim_r7c3 : ∀ v0 v1 : ℤ, ((((v1 ^ 3) + (v1 ^ 2)) - v1) = (((v0 ^ 4) + v0) + (2 : ℤ))) → False :=
  by adynatos 3 using AdynatosStep18 1 0
#print axioms AdynatosClaim_r7c3

theorem AdynatosClaim_r9c3 : ∀ v0 v1 : ℤ, (((v1 ^ 3) - v1) = ((((v0 ^ 4) - (v0 ^ 2)) + v0) + (2 : ℤ))) → False :=
  by adynatos 3 using AdynatosStep19 1 0
#print axioms AdynatosClaim_r9c3

theorem AdynatosClaim_r10c3 : ∀ v0 v1 : ℤ, (((v1 ^ 3) - v1) = ((((v0 ^ 4) - (v0 ^ 2)) + v0) - (2 : ℤ))) → False :=
  by adynatos 3 using AdynatosStep20 1 0
#print axioms AdynatosClaim_r10c3
