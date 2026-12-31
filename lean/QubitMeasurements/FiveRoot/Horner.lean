import QubitMeasurements.FiveRoot.Parameter
import QubitMeasurements.FiveRoot.Isolation

/-!
# A reduced Horner certificate

Each row is a remainder in the degree-eleven parameter field.
The multiplier in each proof certifies the corresponding division
by the original polynomial. No row involves a power of the parameter
larger than degree nineteen after multiplication.
-/

noncomputable section
namespace QubitSettings.FiveRoot
open Five
private def row0 (_ : ℝ) : ℝ := 4096

private def row1 (x : ℝ) : ℝ :=
  -16384*x^9 + 8192*x^8 + 20480*x^5 - 10240*x^4 - 16384*x^3 + 12288*x^2 - 4096*x - 134656

set_option maxHeartbeats 800000 in
private lemma step1 (x : ℝ) (_h : poly x = 0) :
    row0 x * squareValue x - 149504 = row1 x := by
  unfold row0 row1 squareValue
  ring

private def row2 (x : ℝ) : ℝ :=
  81920*x^10 + 399360*x^9 - 236544*x^8 + 16384*x^7 + 32768*x^6 - 687616*x^5 + 314112*x^4 + 533504*x^3 - 397824*x^2 + 138240*x + 1780352

set_option maxHeartbeats 800000 in
private lemma step2 (x : ℝ) (h : poly x = 0) :
    row1 x * squareValue x + 2273088 = row2 x := by
  unfold row1 row2 squareValue
  unfold poly at h
  linear_combination (-1024*x^7 + 512*x^6 - 512*x^5 + 256*x^4 + 1024*x^3 - 512*x^2 - 2048*x + 1536) * h

private def row3 (x : ℝ) : ℝ :=
  -2066432*x^10 - 4167168*x^9 + 4220160*x^8 - 1456128*x^7 - 982016*x^6 + 9793408*x^5 - 4515136*x^4 - 6310016*x^3 + 4839040*x^2 - 1763648*x - 12689280

set_option maxHeartbeats 800000 in
private lemma step3 (x : ℝ) (h : poly x = 0) :
    row2 x * squareValue x - 19266896 = row3 x := by
  unfold row2 row3 squareValue
  unfold poly at h
  linear_combination (5120*x^8 + 24960*x^7 - 12224*x^6 + 13504*x^5 - 4064*x^4 - 36224*x^3 + 25280*x^2 + 51392*x - 41280) * h

private def row4 (x : ℝ) : ℝ :=
  27276800*x^10 + 22565632*x^9 - 48804096*x^8 + 20878848*x^7 + 10265600*x^6 - 73566912*x^5 + 37088896*x^4 + 39260512*x^3 - 31325120*x^2 + 12209552*x + 55761440

set_option maxHeartbeats 800000 in
private lemma step4 (x : ℝ) (h : poly x = 0) :
    row3 x * squareValue x + 103412864 = row4 x := by
  unfold row3 row4 squareValue
  unfold poly at h
  linear_combination (-129152*x^8 - 260448*x^7 + 199184*x^6 - 221232*x^5 + 38216*x^4 + 501472*x^3 - 456816*x^2 - 502024*x + 550928) * h

private def row5 (x : ℝ) : ℝ :=
  -198076416*x^10 - 95941376*x^9 + 347233920*x^8 - 103584512*x^7 - 70537792*x^6 + 343678784*x^5 - 203844320*x^4 - 159880384*x^3 + 132315520*x^2 - 56746592*x - 153705896

set_option maxHeartbeats 800000 in
private lemma step5 (x : ℝ) (h : poly x = 0) :
    row4 x * squareValue x - 370167904 = row5 x := by
  unfold row4 row5 squareValue
  unfold poly at h
  linear_combination (1704800*x^8 + 1410352*x^7 - 2197856*x^6 + 2010104*x^5 - 457328*x^4 - 3592880*x^3 + 4646592*x^2 + 2346670*x - 4775596) * h

private def row6 (x : ℝ) : ℝ :=
  744653824*x^10 + 459925248*x^9 - 1412836992*x^8 + 93461888*x^7 + 387759488*x^6 - 1117944736*x^5 + 729650784*x^4 + 510387744*x^3 - 418904736*x^2 + 202970936*x + 231606544

set_option maxHeartbeats 800000 in
private lemma step6 (x : ℝ) (h : poly x = 0) :
    row5 x * squareValue x + 875944512 = row6 x := by
  unfold row5 row6 squareValue
  unfold poly at h
  linear_combination (-12379776*x^8 - 5996336*x^7 + 15512232*x^6 - 9472200*x^5 + 3347504*x^4 + 16743824*x^3 - 29636182*x^2 - 7520172*x + 29051365) * h

private def row7 (x : ℝ) : ℝ :=
  -1207396352*x^10 - 1685609088*x^9 + 2988805184*x^8 + 822171520*x^7 - 1490685248*x^6 + 2522811584*x^5 - 1433223312*x^4 - 1294025792*x^3 + 995530352*x^2 - 524351832*x - 90433456

set_option maxHeartbeats 800000 in
private lemma step7 (x : ℝ) (h : poly x = 0) :
    row6 x * squareValue x - 1278013064 = row7 x := by
  unfold row6 row7 squareValue
  unfold poly at h
  linear_combination (46540864*x^8 + 28745328*x^7 - 65031880*x^6 + 20214032*x^5 - 8280972*x^4 - 59764530*x^3 + 111273984*x^2 + 33499745*x - 116001962) * h

private def row8 (x : ℝ) : ℝ :=
  -84973696*x^10 + 3363987776*x^9 - 2436513280*x^8 - 2836882944*x^7 + 3344274112*x^6 - 3442320496*x^5 + 921098352*x^4 + 2190651624*x^3 - 1532732688*x^2 + 791408884*x - 147743336

set_option maxHeartbeats 800000 in
private lemma step8 (x : ℝ) (h : poly x = 0) :
    row7 x * squareValue x + 996522896 = row8 x := by
  unfold row7 row8 squareValue
  unfold poly at h
  linear_combination (-75462272*x^8 - 105350568*x^7 + 149069188*x^6 - 1289564*x^5 - 18633234*x^4 + 157030942*x^3 - 212086482*x^2 - 141521425*x + 272148318) * h

private def row9 (x : ℝ) : ℝ :=
  2328989824*x^10 - 3157367936*x^9 - 917174688*x^8 + 3381194624*x^7 - 3739826672*x^6 + 2209919360*x^5 + 1042253816*x^4 - 1977961144*x^3 + 1218796160*x^2 - 514831084*x + 14059430

set_option maxHeartbeats 800000 in
private lemma step9 (x : ℝ) (h : poly x = 0) :
    row8 x * squareValue x - 405658244 = row9 x := by
  unfold row8 row9 squareValue
  unfold poly at h
  linear_combination (-5310856*x^8 + 210249236*x^7 - 154937508*x^6 - 72180566*x^5 + 131548378*x^4 - 251235314*x^3 + 115376552*x^2 + 655999275*x/2 - 318429089) * h

private def row10 (x : ℝ) : ℝ :=
  -1673138816*x^10 + 1116467776*x^9 + 1766197760*x^8 - 1339256384*x^7 + 1506538352*x^6 - 386096056*x^5 - 1305914464*x^4 + 659263448*x^3 - 324841512*x^2 + 48594118*x + 152667434

set_option maxHeartbeats 800000 in
private lemma step10 (x : ℝ) (h : poly x = 0) :
    row9 x * squareValue x + 421404504 = row10 x := by
  unfold row9 row10 squareValue
  unfold poly at h
  linear_combination (145561864*x^8 - 197335496*x^7 + 15457514*x^6 + 112656916*x^5 - 226010410*x^4 + 194448418*x^3 + 340956909*x^2/2 - 717584145*x/2 + 426270005/4) * h

private def row11 (_ : ℝ) : ℝ :=
  0

set_option maxHeartbeats 800000 in
private lemma step11 (x : ℝ) (h : poly x = 0) :
    row10 x * squareValue x - 396011825 = row11 x := by
  unfold row10 row11 squareValue
  unfold poly at h
  linear_combination (-104571176*x^8 + 69779236*x^7 + 58101772*x^6 - 48813906*x^5 + 123209533*x^4 - 97075913*x^3/2 - 353743303*x^2/2 + 590986541*x/4 + 209876831/4) * h

private lemma horner (y : ℝ) :
    J y = (((((((((((4096 * y - 149504) * y + 2273088) * y - 19266896) * y + 103412864) * y - 370167904) * y + 875944512) * y - 1278013064) * y + 996522896) * y - 405658244) * y + 421404504) * y - 396011825) := by
  unfold J
  ring

theorem annihilate {x : ℝ} (h : poly x = 0) : J (squareValue x) = 0 := by
  rw [horner, show (4096:ℝ) = row0 x from rfl,
    step1 x h,
    step2 x h,
    step3 x h,
    step4 x h,
    step5 x h,
    step6 x h,
    step7 x h,
    step8 x h,
    step9 x h,
    step10 x h,
    step11 x h, row11]

end QubitSettings.FiveRoot
