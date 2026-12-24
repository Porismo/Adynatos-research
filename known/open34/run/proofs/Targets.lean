import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def AdynatosTarget_r1c1_36aad253d1eafaedc669bb507a72fee46cf5206192b8e12e80eec735379f8fff : Prop := ∀ v0 v1 : ℤ, (((v1 ^ 3) - v1) = (((v0 ^ 4) + ((2 : ℤ) * v0)) - (2 : ℤ))) → False
def AdynatosTarget_r2c1_df34d2b6f74a76827b377710f80c3022d975aad1cba6461eb339103ae02591d0 : Prop := ∀ v0 v1 : ℤ, (((v1 ^ 3) + v1) = (((v0 ^ 4) + v0) + (4 : ℤ))) → False
def AdynatosTarget_r3c1_3e87b313ec8d0a657a2f348b9327be14a528d0ae3827bfa7735c24f836bbcda2 : Prop := ∀ v0 v1 : ℤ, (((v1 ^ 3) + (v0 * v1)) = ((v0 ^ 4) + (4 : ℤ))) → False
def AdynatosTarget_r4c1_70a888a4ca721c46100ab629b91bc3ef703e760b982737668c16f5b39c42f0fd : Prop := ∀ v0 v1 : ℤ, (((v1 ^ 3) + (v0 * v1)) = (((v0 ^ 4) + v0) + (2 : ℤ))) → False
def AdynatosTarget_r5c1_759e0c7872f4305948b730f5f69756c1e3e7fbd7b32689cd588c72165a465bd7 : Prop := ∀ v0 v1 : ℤ, ((((v1 ^ 3) + (v1 ^ 2)) + (v0 * v1)) = ((v0 ^ 4) + (1 : ℤ))) → False
def AdynatosTarget_r6c1_01fc3936e30e619f37f8fb5b640db350663c58f0c8c9a9da6ca21884ec5561f5 : Prop := ∀ v0 v1 : ℤ, (((v1 ^ 3) + (v0 * v1)) = (((v0 ^ 4) + v0) + (3 : ℤ))) → False
def AdynatosTarget_r7c1_db8221b260aac2d1ae61574df0dfec61c7163277a2431b6b305b9d993bc301b0 : Prop := ∀ v0 v1 : ℤ, (((v1 ^ 3) + (v0 * v1)) = (((v0 ^ 4) - v0) - (3 : ℤ))) → False
def AdynatosTarget_r8c1_bdd620552f2e8acf4c57ee6c7dd96c3d2ca6e98da2621301af8f8f7cd3362984 : Prop := ∀ v0 v1 : ℤ, (((v1 ^ 3) + (v0 * v1)) = (((v0 ^ 4) + v0) - (3 : ℤ))) → False
def AdynatosTarget_r9c1_4df795e0f35b440ea46e646b640212708c12eb1b79b5d6cae4e28f6319705eb9 : Prop := ∀ v0 v1 : ℤ, ((((v1 ^ 3) + (v0 * v1)) + v1) = (((v0 ^ 4) - v0) + (1 : ℤ))) → False
def AdynatosTarget_r10c1_1376f7dc6c2b9e3e3cb06be52ebccb6f860f3ac6d1a3627534fe613b8a0d1202 : Prop := ∀ v0 v1 : ℤ, (((v1 ^ 3) + (v1 ^ 2)) = (((v0 ^ 4) + v0) + (4 : ℤ))) → False
def AdynatosTarget_r1c2_b2b4d14f567f694c90881b5e4f396a64f9f6489b94e0bc30a4018d9a32515f51 : Prop := ∀ v0 v1 : ℤ, (((v1 ^ 3) - (v1 ^ 2)) = (((v0 ^ 4) + ((2 : ℤ) * v0)) + (2 : ℤ))) → False
def AdynatosTarget_r2c2_dc835d9a9550efcf682998a3a77b2bc47a60b40b563f08ed1d13ce60da48e389 : Prop := ∀ v0 v1 : ℤ, (((v1 ^ 3) + (v1 ^ 2)) = (((v0 ^ 4) + ((2 : ℤ) * v0)) - (2 : ℤ))) → False
def AdynatosTarget_r3c2_f070de2488cfd351377db63a863a57763b3b3d208fbe00dd93ce79eed6b7ae72 : Prop := ∀ v0 v1 : ℤ, ((((v1 ^ 3) - (v1 ^ 2)) + (v0 * v1)) = ((v0 ^ 4) + (2 : ℤ))) → False
def AdynatosTarget_r4c2_6d8f4a288108139586c5b92217ca579dab1f68d3b4d1bc552c2178c800813a96 : Prop := ∀ v0 v1 : ℤ, (((v1 ^ 3) + v1) = (((v0 ^ 4) + v0) + (6 : ℤ))) → False
def AdynatosTarget_r5c2_0a69806b42344fd5146ad2ef6b4298fc934585245097ab0443e6a09a172aad64 : Prop := ∀ v0 v1 : ℤ, (((v1 ^ 3) + v1) = (((v0 ^ 4) + v0) - (6 : ℤ))) → False
def AdynatosTarget_r6c2_7acf5ebba5fcf5e860d6391260b4ee065aa69df178ef2952f71dc77aa6dc41db : Prop := ∀ v0 v1 : ℤ, (((v1 ^ 3) + ((2 : ℤ) * v1)) = (((v0 ^ 4) + v0) + (4 : ℤ))) → False
def AdynatosTarget_r7c2_44d3c831144f08e70520185b04c48dcd3349740f1641ed909bc294c0bcf82589 : Prop := ∀ v0 v1 : ℤ, (((v1 ^ 3) + v1) = (((v0 ^ 4) + ((2 : ℤ) * v0)) + (4 : ℤ))) → False
def AdynatosTarget_r8c2_0a0cbc4060f39949a18931c9243cf3d251d48a493c0eb82dd8ff2dca840aae3c : Prop := ∀ v0 v1 : ℤ, (((v1 ^ 3) + v1) = (((v0 ^ 4) + ((2 : ℤ) * v0)) - (4 : ℤ))) → False
def AdynatosTarget_r9c2_e35948a0f81830a283917e467830cb5c3bfa34c9ac9d2c1f40af71a26694327e : Prop := ∀ v0 v1 : ℤ, ((((v1 ^ 3) + (v0 * v1)) + v1) = ((v0 ^ 4) + (4 : ℤ))) → False
def AdynatosTarget_r10c2_3a3cd7e6ded78d4900f3e336503fc74295f381042e116e96c82395677639728e : Prop := ∀ v0 v1 : ℤ, ((((v1 ^ 3) + (v0 * v1)) - v1) = ((v0 ^ 4) + (4 : ℤ))) → False
def AdynatosTarget_r1c3_d9e378bb0ff676d7eb0763965af7fef79d5fd160b1b063f9afab67b7b4033b54 : Prop := ∀ v0 v1 : ℤ, ((((v1 ^ 3) + (v0 * v1)) - v1) = ((v0 ^ 4) - (4 : ℤ))) → False
def AdynatosTarget_r2c3_b128947a4054b34915bcf42c66049dea7f6353731f4944e075acde2ae83b6b30 : Prop := ∀ v0 v1 : ℤ, (((v1 ^ 3) + (v0 * v1)) = (((v0 ^ 4) + v0) + (4 : ℤ))) → False
def AdynatosTarget_r3c3_aff96ba4ed04072df27bf7c9212e9011b4388575ccef21b2e4be5ff4e0753257 : Prop := ∀ v0 v1 : ℤ, (((v1 ^ 3) + (v0 * v1)) = (((v0 ^ 4) - v0) - (4 : ℤ))) → False
def AdynatosTarget_r4c3_040af89cc64d50b41a99c3420ca51f890b1d95cdfddc0d356645135372012bb0 : Prop := ∀ v0 v1 : ℤ, (((v1 ^ 3) + (v0 * v1)) = (((v0 ^ 4) + (v0 ^ 2)) + (2 : ℤ))) → False
def AdynatosTarget_r5c3_861cda90b4262f0f1de76525fa336c44deee2efd0dd04cde6fd833e124d80e79 : Prop := ∀ v0 v1 : ℤ, ((((v1 ^ 3) - (v1 ^ 2)) + v1) = (((v0 ^ 4) + v0) + (2 : ℤ))) → False
def AdynatosTarget_r6c3_0abfa0324ae868b8e5cc5efe399dd339b89268b6ec2e13310649db0abdb38f97 : Prop := ∀ v0 v1 : ℤ, ((((v1 ^ 3) + (v1 ^ 2)) + v1) = (((v0 ^ 4) + v0) + (2 : ℤ))) → False
def AdynatosTarget_r7c3_e9ae5394027197046d5011a65d9aa95e7df9dbeef8a80614fb0b4e76b45bb160 : Prop := ∀ v0 v1 : ℤ, ((((v1 ^ 3) + (v1 ^ 2)) - v1) = (((v0 ^ 4) + v0) + (2 : ℤ))) → False
def AdynatosTarget_r8c3_c69c41ef3dd323517a92e275ed40a8d9f127951e11b7fe608fa7277f0a56ea97 : Prop := ∀ v0 v1 : ℤ, ((((v1 ^ 3) + (v0 * v1)) - v1) = (((v0 ^ 4) + v0) + (2 : ℤ))) → False
def AdynatosTarget_r9c3_451d1d7c459de5083beddad619f994936bdb2daa6a58912a2a786944dfddd34f : Prop := ∀ v0 v1 : ℤ, (((v1 ^ 3) - v1) = ((((v0 ^ 4) - (v0 ^ 2)) + v0) + (2 : ℤ))) → False
def AdynatosTarget_r10c3_2c5ff7dbb2d28731637a51ff382b832a62be4d17335341988e8eb406da25d239 : Prop := ∀ v0 v1 : ℤ, (((v1 ^ 3) - v1) = ((((v0 ^ 4) - (v0 ^ 2)) + v0) - (2 : ℤ))) → False
