import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRRRLRRRLLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨2217,1085,10,9⟩,0x1fcfffffffffffffffff3fc,⟨[.left,.left,.left,.left,.right,.right,.right,.left,.right,.right,.right,.left,.left,.right,.left,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 74291251584
def period : Nat := 424

def a0 : Packed := ⟨(2218,1092),.south,0x30c0002030800000000020b00040b0804010000020c01040d050c0c0000030e0806030007070000030e0a030b0b06020000040c0e0a04040400000004040303000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(2220,1086),.south,0x30c0002030800000000020b00040b0a07020000020c01040d08100d0000030e0806030109080001040e0a030b0b07030001060d100d05050601000106060608040101010001010101020200000000000000000000000000⟩
def a128 : Packed := ⟨(2224,1088),.south,0x30c0002030800000000030c00040b0a07020003070e01040d08100d00030a1309060301090800030a130b030b0b07030003090e100d05050601000309070709040101010003030202030300000000000000000000000000⟩
def a192 : Packed := ⟨(2224,1086),.north,0x30c0002030800000101040d00040b0a070201060a0f01040d08100d01070d1309060301090801070d130b030b0b070301070d0f100d0505060101070d080709040101010106070402030300000001010202000000000000⟩
def a256 : Packed := ⟨(2226,1090),.north,0x1050e01020308000003060a1101040b0a0702030b0f1101040d08100d01090f13090603010908020a0f130b030b0b0703020a0f0f100d0505060102080f0a0709040101010106090602030300000001010202000000000000⟩
def a320 : Packed := ⟨(2226,1086),.north,0x1050e01020308000003060a1101040b0a0702030c101101040d08100d020b1013090603010908020b10130b040c0c0803020b1312110e060709030209130f0a0a0502030301070b0904040400000002020303000000000000⟩
def a384 : Packed := ⟨(2222,1090),.south,0x1050e01020308000003060a1101040b0a0702030c101202040d08100d020b10140a0603010908020c11140d050c0c0803030e1816131007070903030e1a130b0b06020303040c0e0a04040400000004040303000000000000⟩
def a424 : Packed := ⟨(2220,1090),.south,0x1050e0103060a000003060a1102070f0d0903030c101203081009130f020b10140b0804010a09020c11140d050c0c0803030e1816131007070903030e1a130b0b06020303040c0e0a04040400000004040303000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a384 64 := Zone.leg (by decide +kernel)
theorem part384 : band.Leg a384 a424 40 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a424 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append (Zone.Leg.append part192 part256) (Zone.Leg.append part320 part384)))
theorem closes : band.checked a0 a424 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRRRLRRRLLRLL
#print axioms TurmiteLean.Highways.Frontier.LLLLRRRLRRRLLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRRRLRRRLLRLL.blank_if_entry
