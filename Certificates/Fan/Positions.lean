module
public import N11.ParallelResearch1.Circ.EnumKernel
public import N16.Cover.Kernel
import CAPNumeral.Hex
/-! # Lookup for the positions of set bits in a 14-bit vector -/
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
@[expose] public section
namespace N16.Graph.Fan
open N11.Circ CAP N16.Cover

noncomputable def lowerTable : Nat := hex% "6543210706543216065432060065432506543106006543150065430500065434065421060065421500654205000654240065410500065414000654040000654306532106006532150065320500065324006531050006531400065304000065330065210500065214000652040000652300065104000065130000650300000652064321060064321500643205000643240064310500064314000643040000643300642105000642140006420400006423000641040000641300006403000006420063210500063214000632040000632300063104000063130000630300000632000621040000621300006203000006220000610300000612000006020000006105432106005432150054320500054324005431050005431400054304000054330054210500054214000542040000542300054104000054130000540300000542005321050005321400053204000053230005310400005313000053030000053200052104000052130000520300000522000051030000051200000502000000510043210500043214000432040000432300043104000043130000430300000432000421040000421300004203000004220000410300000412000004020000004100032104000032130000320300000322000031030000031200000302000000310000210300000212000002020000002100000102000000110000000100000000"
noncomputable def upperTable : Nat := hex% "dcba98770dcba9860dcba97600dcba950dcba87600dcba8500dcba75000dcba40dcb987600dcb98500dcb975000dcb9400dcb875000dcb84000dcb740000dcb30dca987600dca98500dca975000dca9400dca875000dca84000dca740000dca300dc9875000dc984000dc9740000dc93000dc8740000dc830000dc7300000dc20dba987600dba98500dba975000dba9400dba875000dba84000dba740000dba300db9875000db984000db9740000db93000db8740000db830000db7300000db200da9875000da984000da9740000da93000da8740000da830000da7300000da2000d98740000d9830000d97300000d920000d87300000d8200000d72000000d10cba987600cba98500cba975000cba9400cba875000cba84000cba740000cba300cb9875000cb984000cb9740000cb93000cb8740000cb830000cb7300000cb200ca9875000ca984000ca9740000ca93000ca8740000ca830000ca7300000ca2000c98740000c9830000c97300000c920000c87300000c8200000c72000000c100ba9875000ba984000ba9740000ba93000ba8740000ba830000ba7300000ba2000b98740000b9830000b97300000b920000b87300000b8200000b72000000b1000a98740000a9830000a97300000a920000a87300000a8200000a72000000a10000987300000982000009720000009100000872000000810000007100000000"

noncomputable def info (s : Nat) : Nat :=
  let a := slot 32 lowerTable (Nat.land s 127)
  let b := slot 32 upperTable (Nat.shiftRight s 7)
  Nat.add a (Nat.add (Nat.land b 15) (Nat.shiftLeft (Nat.land b 4294967280)
    (Nat.mul 4 (Nat.land a 15))))

noncomputable def count (s : Nat) := Nat.land (info s) 15
noncomputable def positions (s : Nat) := Nat.shiftRight (info s) 4

noncomputable def unionBits (x : Nat) : Nat → Nat :=
  Nat.rec 0 fun i r => Nat.lor r (Nat.shiftLeft 1 (dig x i))

noncomputable def checkOrder (s : Nat) : Bool :=
  let x := positions s
  let d := count s
  Nat.beq (unionBits x d) s &&
    every (fun i => Nat.blt (dig x i) (dig x (Nat.succ i))) (Nat.pred d)

noncomputable def pagesOk (j : Nat) : Bool :=
  every (fun i => checkOrder (Nat.add (Nat.mul 256 j) i)) 256
theorem checked0 : pagesOk 0 = true := by decide +kernel
theorem checked1 : pagesOk 1 = true := by decide +kernel
theorem checked2 : pagesOk 2 = true := by decide +kernel
theorem checked3 : pagesOk 3 = true := by decide +kernel
theorem checked4 : pagesOk 4 = true := by decide +kernel
theorem checked5 : pagesOk 5 = true := by decide +kernel
theorem checked6 : pagesOk 6 = true := by decide +kernel
theorem checked7 : pagesOk 7 = true := by decide +kernel
theorem checked8 : pagesOk 8 = true := by decide +kernel
theorem checked9 : pagesOk 9 = true := by decide +kernel
theorem checked10 : pagesOk 10 = true := by decide +kernel
theorem checked11 : pagesOk 11 = true := by decide +kernel
theorem checked12 : pagesOk 12 = true := by decide +kernel
theorem checked13 : pagesOk 13 = true := by decide +kernel
theorem checked14 : pagesOk 14 = true := by decide +kernel
theorem checked15 : pagesOk 15 = true := by decide +kernel
theorem checked16 : pagesOk 16 = true := by decide +kernel
theorem checked17 : pagesOk 17 = true := by decide +kernel
theorem checked18 : pagesOk 18 = true := by decide +kernel
theorem checked19 : pagesOk 19 = true := by decide +kernel
theorem checked20 : pagesOk 20 = true := by decide +kernel
theorem checked21 : pagesOk 21 = true := by decide +kernel
theorem checked22 : pagesOk 22 = true := by decide +kernel
theorem checked23 : pagesOk 23 = true := by decide +kernel
theorem checked24 : pagesOk 24 = true := by decide +kernel
theorem checked25 : pagesOk 25 = true := by decide +kernel
theorem checked26 : pagesOk 26 = true := by decide +kernel
theorem checked27 : pagesOk 27 = true := by decide +kernel
theorem checked28 : pagesOk 28 = true := by decide +kernel
theorem checked29 : pagesOk 29 = true := by decide +kernel
theorem checked30 : pagesOk 30 = true := by decide +kernel
theorem checked31 : pagesOk 31 = true := by decide +kernel
theorem checked32 : pagesOk 32 = true := by decide +kernel
theorem checked33 : pagesOk 33 = true := by decide +kernel
theorem checked34 : pagesOk 34 = true := by decide +kernel
theorem checked35 : pagesOk 35 = true := by decide +kernel
theorem checked36 : pagesOk 36 = true := by decide +kernel
theorem checked37 : pagesOk 37 = true := by decide +kernel
theorem checked38 : pagesOk 38 = true := by decide +kernel
theorem checked39 : pagesOk 39 = true := by decide +kernel
theorem checked40 : pagesOk 40 = true := by decide +kernel
theorem checked41 : pagesOk 41 = true := by decide +kernel
theorem checked42 : pagesOk 42 = true := by decide +kernel
theorem checked43 : pagesOk 43 = true := by decide +kernel
theorem checked44 : pagesOk 44 = true := by decide +kernel
theorem checked45 : pagesOk 45 = true := by decide +kernel
theorem checked46 : pagesOk 46 = true := by decide +kernel
theorem checked47 : pagesOk 47 = true := by decide +kernel
theorem checked48 : pagesOk 48 = true := by decide +kernel
theorem checked49 : pagesOk 49 = true := by decide +kernel
theorem checked50 : pagesOk 50 = true := by decide +kernel
theorem checked51 : pagesOk 51 = true := by decide +kernel
theorem checked52 : pagesOk 52 = true := by decide +kernel
theorem checked53 : pagesOk 53 = true := by decide +kernel
theorem checked54 : pagesOk 54 = true := by decide +kernel
theorem checked55 : pagesOk 55 = true := by decide +kernel
theorem checked56 : pagesOk 56 = true := by decide +kernel
theorem checked57 : pagesOk 57 = true := by decide +kernel
theorem checked58 : pagesOk 58 = true := by decide +kernel
theorem checked59 : pagesOk 59 = true := by decide +kernel
theorem checked60 : pagesOk 60 = true := by decide +kernel
theorem checked61 : pagesOk 61 = true := by decide +kernel
theorem checked62 : pagesOk 62 = true := by decide +kernel
theorem checked63 : pagesOk 63 = true := by decide +kernel
end N16.Graph.Fan
