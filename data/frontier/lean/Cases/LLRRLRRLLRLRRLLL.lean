import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRRLLRLRRLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1256,-1724,11,11⟩,0x780f81f1fe7fdffffffffffffffff,⟨[.left,.left,.right,.right,.left,.right,.right,.left,.left,.right,.left,.right,.right,.left,.left,.left],by decide⟩,(0,-2)⟩
def clock : Nat := 22727575339
def period : Nat := 220

def a0 : Packed := ⟨(1260,-1715),.west,0xd0804000000000000000f0a0502000000000000000c060401000000000e0f0d0a050201000000080d0a0908020100000004070a0806040100000000020507060301000000000001040402010000000000000101010100000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(1262,-1719),.west,0x10e090500000000000000110d0805020000000000000e0a0704020000000e0f0d0c080402000000080d0a090a050200000004070b0806060401000000020508070402010100000001040504020000000000000101020200000000000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(1264,-1721),.east,0x10e090500000000000000110e090502000000000000100d0804020000000f100e0e0a0502000000090f0d0b0a060401000004080d0c0807050201000002050a090504020100000001040705020101000000000102040401000000000000000101010100000000000000000000000000000000⟩
def a192 : Packed := ⟨(1262,-1721),.west,0x10e090500000000000000110e090502000000000000100d0804020000000f100f0f0a0502000000090f0f0e0b060401000005090e0e0a08050201000205080c090605020100000204070906040201000000000205070502010000000000010404020100000000000001010101000000000000⟩
def a220 : Packed := ⟨(1260,-1717),.west,0x10e090500000000000000110e090502000000000000100d0804020000000f10100f0a0502000000090f10100c060401000005090e0f0d0a050201000205080d0a0908020100000204070a08060401000000000205070603010000000000010404020100000000000001010101000000000000⟩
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
end TurmiteLean.Highways.Frontier.LLRRLRRLLRLRRLLL
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRLLRLRRLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRLLRLRRLLL.blank_if_entry
