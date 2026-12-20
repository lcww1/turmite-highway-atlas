import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRLLLRLLRLRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨404,345,9,10⟩,0x3f9fbffffbf9fc3e0703804,⟨[.left,.left,.left,.left,.right,.left,.left,.left,.right,.left,.left,.right,.left,.right,.left,.right],by decide⟩,(2,2)⟩
def clock : Nat := 346655215
def period : Nat := 268

def a0 : Packed := ⟨(406,345),.east,0x405050400000000040a0c0b0500000000050c0d0e0000000000060e0e010000000004090c0f01000000000000040c0100000000000004090f0000000000000000070000⟩
def a64 : Packed := ⟨(408,353),.west,0x20100000404000000020605070a04000000040b0e0e0700000000050d0f0f0000000000060f10020000000004090d1102000000000000061003000000000000050d120000000000000000080000⟩
def a128 : Packed := ⟨(408,353),.west,0x40404040000000000040a0904000404000001060b07070a04000001050e110e0700000000060f100f0000000000060f10020000000004090d1102000000000000061003000000000000050d120000000000000000080000⟩
def a192 : Packed := ⟨(410,351),.west,0x405050400000000040a0c0b0500040400040a0c0e09070a040003070a10120e0700000303060f100f0000000000060f10020000000004090d1102000000000000061003000000000000050d120000000000000000080000⟩
def a256 : Packed := ⟨(410,351),.east,0x405050400000000040a0c0b0500040400050c0d0e09070a0400060d0e11120e070004090b0e11100f00000404040b1010020000000004090d1102000000000000061003000000000000050d120000000000000000080000⟩
def a268 : Packed := ⟨(408,347),.east,0x405050400000000040a0c0b0500040400050c0d0e09070a0400060e0e11120e070004090c0f11100f00000404040c1110020000000004090f1302000000000000071203000000000000050d120000000000000000080000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a268 12 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a268 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a268 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRLLLRLLRLRLR
#print axioms TurmiteLean.Highways.Frontier.LLLLRLLLRLLRLRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRLLLRLLRLRLR.blank_if_entry
