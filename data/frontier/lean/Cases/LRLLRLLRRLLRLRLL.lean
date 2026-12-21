import Propagation

namespace TurmiteLean.Highways.Frontier.LRLLRLLRRLLRLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨731,1337,12,9⟩,0xffcffffffffffff3f83fc0fe030,⟨[.left,.right,.left,.left,.right,.left,.left,.right,.right,.left,.left,.right,.left,.right,.left,.left],by decide⟩,(2,2)⟩
def clock : Nat := 5670026784
def period : Nat := 220

def a0 : Packed := ⟨(732,1338),.north,0x101010101020201000000010304020202050704030000010305050202050909060000000103060805030000000000000001040a0d07040000000000000104070f030a0400000000000000050a00000000⟩
def a64 : Packed := ⟨(734,1342),.south,0x101010101010000000000000204020202030402010000000205050202030607040300000103060804020509090600000001030b0f07030000000000000002070f10080500000000000002050710040b0500000000000000050a00000000⟩
def a128 : Packed := ⟨(738,1340),.north,0x10101010102020202010000020402020205070505020000020505020205090907050000010306080503060a0a0700000103050d10070300000000000102050a1010080500000000000002060911040b0500000000000000060b00000000⟩
def a192 : Packed := ⟨(734,1344),.north,0x101010101020201000000010304020202050703020201010305050202040808050502000103060804020509090705000001040a0b0503060a0a0700000104070e10070300000000000102050a1010080500000000000002060911040b0500000000000000060b00000000⟩
def a220 : Packed := ⟨(734,1340),.north,0x10101010102020100000001030402020205070403020101030505020205090906050200010306080503060a090705000001040a0d0704070a0a0700000104070f130a0400000000000102050a1112090500000000000002060911040b0500000000000000060b00000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a220 28 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a220 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a220 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLLRLLRRLLRLRLL
#print axioms TurmiteLean.Highways.Frontier.LRLLRLLRRLLRLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLLRLLRRLLRLRLL.blank_if_entry
