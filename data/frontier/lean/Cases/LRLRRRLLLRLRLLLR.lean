import Propagation

namespace TurmiteLean.Highways.Frontier.LRLRRRLLLRLRLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1701,-2422,10,8⟩,0x183f87f9ff7fcff3fc7f,⟨[.left,.right,.left,.right,.right,.right,.left,.left,.left,.right,.left,.right,.left,.left,.left,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 77956551512
def period : Nat := 232

def a0 : Packed := ⟨(-1692,-2416),.south,0xa00000000000b0e02050d050300000000050803000603010000000405090a080200000000030301010302000000000001000001010000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-1696,-2416),.north,0xa00000000000c0f02050e070400000000060a04030a050200000005080b0c0c0401020100040402020505030301000001000001040401000000000000000101000000000000000000000000⟩
def a128 : Packed := ⟨(-1696,-2420),.south,0x10b00000000000c0f030610090400000000060b05060d050200000005080d100f0501020100040604060a06030301000004030405040401000000010303010101000000000001010000000000⟩
def a192 : Packed := ⟨(-1698,-2418),.north,0x10b00000000000c0f030610090400000000060b05060e070401000005080d11140a030301000406040712100603010000040305090a0802000000010303010103020000000001010000010100⟩
def a232 : Packed := ⟨(-1694,-2418),.south,0x10b00000000000c0f0306110b0500000000080e0607100a06010000080b0e12150d050301000508050813100603010000050405090a0802000000010303010103020000000001010000010100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a232 40 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a232 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a232 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLRRRLLLRLRLLLR
#print axioms TurmiteLean.Highways.Frontier.LRLRRRLLLRLRLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLRRRLLLRLRLLLR.blank_if_entry
