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
def AdynatosTarget_E10645050_1_286d66ee6e4f714faa962d28e8e12d911b593aa972a3260b3cd69974244c8e76 : Prop := ∀ v0 v1 : ℤ, (((((((v0 ^ 4) + (v0 * v1)) + v0) + (v1 ^ 3)) + ((2 : ℤ) * v1)) + (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E128544_53_881a14dbe84aa3a12a683579c1dc0970072b339eff1e4f42e94d3ddc903ebeca : Prop := ∀ v0 v1 : ℤ, ((((((-(v0 ^ 4)) + (v0 * v1)) + v0) + (v1 ^ 3)) + (5 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E131016_35_0fcf268313558ee9b9c20757a1f4635ea7d83f7f046d966e133be601c880ce0f : Prop := ∀ v0 v1 : ℤ, (((((((v0 ^ 4) - (v0 ^ 2)) + v0) + (v1 ^ 3)) - v1) + (3 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E1632241_8_cfb6cc81e1d58112afc4605de061b25b5dffb70345502e86b0fb45bc99b6ed2c : Prop := ∀ v0 v1 : ℤ, ((((((v0 ^ 4) + (v0 * v1)) + (v1 ^ 3)) + (v1 ^ 2)) - (3 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E1774175_6_0324896297347226d6294c6fc3c6e19e0e57421a9a44040294ff8f80e54ed64b : Prop := ∀ v0 v1 : ℤ, (((((((v0 ^ 4) + (v0 * v1)) - v0) + (v1 ^ 3)) + ((2 : ℤ) * v1)) - (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E20471250_1_eb145ddf98685ac6c54385d8615bb4fa5d6a1601f02f8747e5670f686837f8fb : Prop := ∀ v0 v1 : ℤ, ((((((v0 ^ 4) + v0) + (v1 ^ 3)) + ((4 : ℤ) * v1)) + (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E3013368_5_240d9de9a50e894bd522c136fd4e78d2960345692b4b8095f71329571afb1c26 : Prop := ∀ v0 v1 : ℤ, (((((((v0 ^ 4) + v0) + (v1 ^ 3)) + (v1 ^ 2)) - v1) + (3 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E524064_25_a737e87566ddb1c7e3e68d9ab61939565a20ff29e690980922c5db06279db5c2 : Prop := ∀ v0 v1 : ℤ, ((((((v0 ^ 4) + v0) + (v1 ^ 3)) - ((2 : ℤ) * v1)) + (5 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E5650065_2_b3393bcf14b3d5e0378e8cf1c126b03b49eb53d45089f11dd891eb58331817c4 : Prop := ∀ v0 v1 : ℤ, (((((((v0 ^ 4) + ((2 : ℤ) * v0)) + (v1 ^ 3)) + (v1 ^ 2)) + v1) - (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E567736_15_f7f77b8565f612d738b825d0d8a33da3bcd3dee0f1e51bfab4d27f6b03d1df18 : Prop := ∀ v0 v1 : ℤ, (((((((v0 ^ 4) + (v0 * v1)) - v0) + (v1 ^ 3)) - v1) + (3 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E567736_25_693bf6651ec791376d5ece618bc4e989d5068dc7b5a07cae4065b6bcfdc831a9 : Prop := ∀ v0 v1 : ℤ, ((((((v0 ^ 4) + (v0 * v1)) + (v1 ^ 3)) - ((2 : ℤ) * v1)) + (3 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E6141375_2_01fa55aa6c50133414ad8c0a2281bad6c9ba4ae6df9069be5d799200758dcd1a : Prop := ∀ v0 v1 : ℤ, ((((((v0 ^ 4) + ((2 : ℤ) * v0)) + (v1 ^ 3)) + ((3 : ℤ) * v1)) - (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E8516040_1_30cfacb4831227912de1857cda4c3f594e63cf1125b98291c0eeae6f6710cebe : Prop := ∀ v0 v1 : ℤ, (((((((v0 ^ 4) + (v0 * v1)) + v0) + (v1 ^ 3)) + v1) + (3 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E922571_8_84c34a43536db2cf107c2fdd8350ec1d0189952aa0bfa9d5481e7a3990d73266 : Prop := ∀ v0 v1 : ℤ, (((((v0 ^ 4) + (((2 : ℤ) * v0) * v1)) + (v1 ^ 3)) - (3 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E109644015_2_4302dd4c9e66da5376992b26e98a39798c49345df2c52cfb45b8cd42596e5c19 : Prop := ∀ v0 v1 : ℤ, (((((((v0 ^ 4) + (v0 * v1)) + v0) + ((2 : ℤ) * (v1 ^ 3))) + v1) - (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E11283753_4_0ad845b2ff2e2d61202dddcfd622bb748dc40a9a5e282a552cd8bb17458bb7e3 : Prop := ∀ v0 v1 : ℤ, (((((((2 : ℤ) * (v0 ^ 4)) + (v0 * v1)) + v0) + (v1 ^ 3)) - (2 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E114892895_2_e12af264b0ae868e2e0cec72d682c51295eb844fde33595f524a2b7474629881 : Prop := ∀ v0 v1 : ℤ, (((((((2 : ℤ) * (v0 ^ 5)) + (v0 * v1)) + (v1 ^ 3)) + v1) - (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E121907931450_1_b60ee6aebdc3daeb04240c0a25ac717100b896858e16a39b0f8c0eb1bca4a9b2 : Prop := ∀ v0 v1 : ℤ, (((((((4 : ℤ) * (v0 ^ 4)) + v0) + (v1 ^ 3)) + ((2 : ℤ) * v1)) + (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E12794531250_1_7ce775739e493a2dd37ee49dc380a30b6b2e0c7685ca84d98cf33d8d108fb938 : Prop := ∀ v0 v1 : ℤ, ((((((v0 ^ 4) + v0) + (v1 ^ 3)) + ((8 : ℤ) * v1)) + (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E146192020_1_5177c2fffb41a713ea1e5f596a00e77f2b94c5989d016744bb9473d5e786dc18 : Prop := ∀ v0 v1 : ℤ, ((((((v0 ^ 4) + (v0 * v1)) + ((2 : ℤ) * (v1 ^ 3))) + v1) + (2 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E15974796743854_1_1cc8cb2399d93d91a67c24be8546adc46b831a985ca7f56f873913a6c7e7530c : Prop := ∀ v0 v1 : ℤ, (((((v0 ^ 4) + (v0 * v1)) + ((5 : ℤ) * (v1 ^ 3))) + (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E169476618655547086_1_3b486ecf2a6761b34c1423189357ee8f7673a116c9d8aa045ec78e7d9c722137 : Prop := ∀ v0 v1 : ℤ, (((((v0 ^ 4) + (v0 * v1)) + ((7 : ℤ) * (v1 ^ 3))) + (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E172941738_53_5254d83b5bc133289c458c15bfffb5570ae58041772fc951922e9af85b04bc60 : Prop := ∀ v0 v1 : ℤ, ((((((-(v0 ^ 4)) + v0) + (v1 ^ 3)) + ((4 : ℤ) * (v1 ^ 2))) + (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E173017546_1_970b20f66766bf1c0e62bf76a52e6cdc8a0eb524165e0bcd8ed9352c8368b65c : Prop := ∀ v0 v1 : ℤ, (((((((2 : ℤ) * (v0 ^ 4)) + (v0 * v1)) + (v1 ^ 3)) + (v1 ^ 2)) + (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E17456091721521349858_1_fa54d03573d6fd3350094ba7dd475f66f9dfe7d67768f7371b34f8b6204cacc5 : Prop := ∀ v0 v1 : ℤ, (((((v0 ^ 4) + (v0 * v1)) + ((8 : ℤ) * (v1 ^ 3))) + (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E178955900790_1_12c47f33386da373e5fc4905fcdf23089ae81ae0d2c9624c4486e5d5bba90223 : Prop := ∀ v0 v1 : ℤ, ((((((v0 ^ 4) + v0) + ((4 : ℤ) * (v1 ^ 3))) + v1) + (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E188062550_1_07a8e35b683dd3e5f02202dfe5edab0d9d2005a20b63b2d6b3789c25b7abbe85 : Prop := ∀ v0 v1 : ℤ, (((((((2 : ℤ) * (v0 ^ 4)) + (v0 * v1)) + (v1 ^ 3)) + ((2 : ℤ) * v1)) + (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E1898543151481110_1_a0e053b755ef3cfabdef150ed87b3c9d0b174d9cc57a603c6b3f6b27ddaf1238 : Prop := ∀ v0 v1 : ℤ, ((((((v0 ^ 4) + v0) + ((6 : ℤ) * (v1 ^ 3))) + v1) + (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E189854315148111_10_952311dbc01b56fac7cd35af6d99a55256d87d30fbf893a2ae4a36639e4897e3 : Prop := ∀ v0 v1 : ℤ, ((((((v0 ^ 4) + v0) + ((6 : ℤ) * (v1 ^ 3))) - v1) - (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E20141644294063095990_1_c4d89ae2bf49d977471bb9111b96b1b6692ecc13bc21a8352b5db2a59d89576c : Prop := ∀ v0 v1 : ℤ, ((((((v0 ^ 4) + v0) + ((8 : ℤ) * (v1 ^ 3))) + v1) + (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E21130708118_5_a4144a88225e163d1a17d6c2b9bc6ab97f04d459589e7971fc919ceb9a465944 : Prop := ∀ v0 v1 : ℤ, (((((((4 : ℤ) * (v0 ^ 4)) + (v0 * v1)) + (v1 ^ 3)) - v1) + (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E2324453118_1_4cfbb17ecdb0c748a1cc9e0db732f76366e317d095ba7acbd945a1e10cc7c356 : Prop := ∀ v0 v1 : ℤ, (((((((2 : ℤ) * (v0 ^ 4)) + (v0 * v1)) + v0) + ((2 : ℤ) * (v1 ^ 3))) + (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E2366793637_2_8f47ae82ec1a6dc48248ad2b0a3603bea46c841889cc2c198f5db8602d3d01a4 : Prop := ∀ v0 v1 : ℤ, ((((((2 : ℤ) * (v0 ^ 5)) + (v0 * v1)) + ((2 : ℤ) * (v1 ^ 3))) - (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E255890625_2_8b8395389478f4cca762789e09ff7544bf636ffd309ca8e0b596268bcca607e9 : Prop := ∀ v0 v1 : ℤ, ((((((v0 ^ 4) + v0) + (v1 ^ 3)) + ((6 : ℤ) * v1)) - (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E2606153895_2_4516c4ff240616626e7cacabcf10d809865662f094d035b8cefdf7830910e662 : Prop := ∀ v0 v1 : ℤ, ((((((v0 ^ 4) + ((2 : ℤ) * v0)) + ((3 : ℤ) * (v1 ^ 3))) + v1) - (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E34653732_1_52107167639ca1940c101e6485d05d2743b8ff55a955110f797f7e8ef5c895a5 : Prop := ∀ v0 v1 : ℤ, ((((((v0 ^ 4) + v0) + (v1 ^ 3)) + ((2 : ℤ) * (v1 ^ 2))) + (2 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E3471924_25_7fa98e774a17d80c83f993ab77cb0ddb2865b4c07acc098367b2072cb653ec43 : Prop := ∀ v0 v1 : ℤ, (((((((2 : ℤ) * (v0 ^ 4)) + v0) + (v1 ^ 3)) - ((2 : ℤ) * v1)) + (2 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E357608172_5_0cae6275953584058e66fc6325baee53cf256c6c6c416028b46f1e7783f11e56 : Prop := ∀ v0 v1 : ℤ, (((((((2 : ℤ) * (v0 ^ 4)) + v0) + ((2 : ℤ) * (v1 ^ 3))) - v1) + (2 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E357911801580_1_4dd596b94ac0d423fe715ddb025ad573380169beba27a8b97f40fe9578ac750e : Prop := ∀ v0 v1 : ℤ, ((((((v0 ^ 4) + v0) + ((4 : ℤ) * (v1 ^ 3))) + v1) + (2 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E365480050_1_d23d2dcfee0d2934fb1cfcbfa4167555da43911975724197b220a3e8e473db0b : Prop := ∀ v0 v1 : ℤ, ((((((v0 ^ 4) + (v0 * v1)) + ((2 : ℤ) * (v1 ^ 3))) + ((2 : ℤ) * v1)) + (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E36548005_6_bb4508d7c36ee9342bb26bd93d89a5cfc6031db161f6496924d0ed383febf4a5 : Prop := ∀ v0 v1 : ℤ, (((((((v0 ^ 4) + (v0 * v1)) - v0) + ((2 : ℤ) * (v1 ^ 3))) + v1) - (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E3761251_12_aae5bc28364a8a4bf5addc056c45dbd7911ad0bfd805b3e5c4169e37b63270fb : Prop := ∀ v0 v1 : ℤ, (((((((2 : ℤ) * (v0 ^ 4)) + (v0 * v1)) - v0) + (v1 ^ 3)) - (2 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E3761251_8_33912eba752eb117071f2a68943433fc51b51d9191901d80752588dbf82f43f0 : Prop := ∀ v0 v1 : ℤ, ((((((2 : ℤ) * (v0 ^ 4)) + (v0 * v1)) + (v1 ^ 3)) - (3 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E379708630296222_5_81b61f2f04c21342b829b5e6683837d63e7f8a65d8fef092297458b56d2a4910 : Prop := ∀ v0 v1 : ℤ, ((((((v0 ^ 4) + v0) + ((6 : ℤ) * (v1 ^ 3))) - v1) + (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E3874088530_1_80ca75a9f22b76658601558a9555830860877b78c06b9d46504a5136ea63d9e7 : Prop := ∀ v0 v1 : ℤ, (((((((2 : ℤ) * (v0 ^ 4)) + (v0 * v1)) + ((2 : ℤ) * (v1 ^ 3))) + v1) + (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E39796110_1_1d9eb56c8c645584bf665b0080ba88d4def241e6688a4757971ececc7f98f9d3 : Prop := ∀ v0 v1 : ℤ, ((((((v0 ^ 4) + ((6 : ℤ) * v0)) + (v1 ^ 3)) + v1) + (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E39903111859_2_a3f3c115a8d4db0a39920765720876453f0fe3d1253d93e9b991931e08653e99 : Prop := ∀ v0 v1 : ℤ, ((((((2 : ℤ) * (v0 ^ 4)) + (v0 * v1)) + ((3 : ℤ) * (v1 ^ 3))) - (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E41065338418_1_e89395eb0ba04bbda9ec03c349f009f95ccd1d34285a6559b63a90e4e3fb10e6 : Prop := ∀ v0 v1 : ℤ, ((((((3 : ℤ) * (v0 ^ 4)) + (v0 * v1)) + ((2 : ℤ) * (v1 ^ 3))) + (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E4517333418_1_125af4410a95ab445c0e2a970b1ec03e539e6f3b0131c71208ae70c263648949 : Prop := ∀ v0 v1 : ℤ, ((((((v0 ^ 4) + (v0 * v1)) + v0) + ((3 : ℤ) * (v1 ^ 3))) + (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E465285342054_1_72e4c1a10d2ef27ec57500c446ed7387b4ea22cb5177049864394855b4b9a059 : Prop := ∀ v0 v1 : ℤ, ((((((v0 ^ 4) + (v0 * v1)) + v0) + ((4 : ℤ) * (v1 ^ 3))) + (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E50598750_1_044e38d80caffb808af73796c6028e3b119940a004a57aad112c07b970619a65 : Prop := ∀ v0 v1 : ℤ, ((((((v0 ^ 5) + v0) + (v1 ^ 3)) + ((4 : ℤ) * v1)) + (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E62109375_206_6cac6d0116b103e1aa847e0154f333d1aeadb702904a08080ce1525c91312ad1 : Prop := ∀ v0 v1 : ℤ, ((((((v0 ^ 4) + v0) - (v1 ^ 3)) + ((8 : ℤ) * v1)) - (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E65786409_2_11ea4f5a92dce21ce4c91cfc31df3d82094c9f4119abf597272c6fc4de7df1ca : Prop := ∀ v0 v1 : ℤ, ((((((v0 ^ 4) + (v0 * v1)) + ((2 : ℤ) * v0)) + ((2 : ℤ) * (v1 ^ 3))) - (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E7309601_20_0726f2ee4d33f801dc1857500b2a77fca4b0d731cb5f89b48cd005ad49d8e284 : Prop := ∀ v0 v1 : ℤ, ((((((v0 ^ 4) + (v0 * v1)) + ((2 : ℤ) * (v1 ^ 3))) - v1) - (2 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E7522502_5_3d518595fb276d7f3a12ae5091fa01227ef48ce66736c9890323e3522f10b728 : Prop := ∀ v0 v1 : ℤ, (((((((2 : ℤ) * (v0 ^ 4)) + (v0 * v1)) + (v1 ^ 3)) - v1) + (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E774817706_3_2fd8e1499906e8ad6acaa1b971b17192a44c30fd3e47ca17f7d9b541077ae27d : Prop := ∀ v0 v1 : ℤ, (((((((2 : ℤ) * (v0 ^ 4)) + (v0 * v1)) - v0) + ((2 : ℤ) * (v1 ^ 3))) + (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E775475570090_1_dc767435deb2f076c22b5d835001b4d498cbe450ef2be892de3549bafbff9a4b : Prop := ∀ v0 v1 : ℤ, ((((((v0 ^ 4) + (v0 * v1)) + ((4 : ℤ) * (v1 ^ 3))) + v1) + (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E77547557009_4_ff71e2cc835cd67e0d0e0184f74d7680e68245ecda81b56d6a3d79a637f3c84f : Prop := ∀ v0 v1 : ℤ, (((((v0 ^ 4) + (v0 * v1)) + ((4 : ℤ) * (v1 ^ 3))) - (2 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E884358_23_8f1c6fe34e4bb287a7eaf6e42abc61029b80083ff9963a0e08f519572c2ee52b : Prop := ∀ v0 v1 : ℤ, ((((((v0 ^ 4) + ((4 : ℤ) * v0)) + (v1 ^ 3)) - (v1 ^ 2)) + (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E918323898_1_6122d72eb124c93609a7c31d8ccc64ef22ca6fffff7ba211bb7ddf2896aa0a0e : Prop := ∀ v0 v1 : ℤ, (((((((2 : ℤ) * (v0 ^ 4)) + v0) + (v1 ^ 3)) + ((2 : ℤ) * (v1 ^ 2))) + (1 : ℤ)) = (0 : ℤ)) → False
def AdynatosTarget_E949271575740555_2_3921e34e8859f91f3c95d15476eb9f359bd0704b1a1b705fee905fc299d766ad : Prop := ∀ v0 v1 : ℤ, ((((((v0 ^ 4) + v0) + ((6 : ℤ) * (v1 ^ 3))) + v1) - (1 : ℤ)) = (0 : ℤ)) → False
