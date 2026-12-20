import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLRRLLLRLRRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨351,391,8,6⟩,0xfcfefffffefc,⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.left,.right,.right,.right,.right],by decide⟩,(1,1)⟩
def clock : Nat := 866094898
def period : Nat := 202

def a0 : Packed := ⟨(353,391),.north,0x50503030101000006020d0707050400060400050c0d0900050f0f080b020000010902010f0000⟩
def a64 : Packed := ⟨(357,393),.south,0x101010100000000010a0a0504010100020c070f0807050402080501070e0d09010710100c0e020001020a0303110000⟩
def a128 : Packed := ⟨(353,391),.south,0x303020200000000030d0b0605020200030e0c140a090705030b0b0609100f0a010811100d10030001020a0303110000⟩
def a192 : Packed := ⟨(353,395),.north,0x50503030101000006120d0707040300061410150c0c0805050f0f080a110f0a010912110e10030001020a0304120000⟩
def a202 : Packed := ⟨(354,392),.north,0x50503030101000006120d0707050400061410150c0d0905050f0f080b120f0a010912110f11030001020a0305130000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a202 10 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a202 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a202 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLRRLLLRLRRRR
#print axioms TurmiteLean.Highways.Frontier.LLLLLRRLLLRLRRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLRRLLLRLRRRR.blank_if_entry
