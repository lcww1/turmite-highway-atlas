import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLLRLLLRRLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-644,1439,11,11⟩,0x7fffffffffeffc7f83f07e07c07806,⟨[.left,.left,.right,.right,.right,.left,.left,.right,.left,.left,.left,.right,.right,.left,.right,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 12842006224
def period : Nat := 276

def a0 : Packed := ⟨(-634,1446),.north,0x101010101010000000001030504040402010000000007070a080404020100000000000d0805050401000000000000000a080301000000000000000d0803010000000000000000080501000000000000000000050100000000000000000000010000⟩
def a64 : Packed := ⟨(-636,1446),.south,0x204040202020000000002050908080703020000000008090b0b0704030200000000000d0806080702000000000000000a0b0702000000000000000d0905020000000000000000090601000000000000000000050100000000000000000000010000⟩
def a128 : Packed := ⟨(-638,1446),.north,0x101010101010101000000010405050303040201000002060b090807040402010000080a0d0d0805050401000000000e09070a0803010000000000000b0d0803010000000000000e0a06040100000000000000090602010000000000000000050100000000000000000000010000⟩
def a192 : Packed := ⟨(-640,1446),.south,0x101010102020202000000010405060507070302000002060b0a0a0a060403020000080a0d0d0806080702000000000e09070a0b07020000000000000b0d0907040000000000000e0a07080400000000000000090704020000000000000000060200000000000000000000010000⟩
def a256 : Packed := ⟨(-642,1446),.north,0x1010101010100000101010204030304020100010405060608070404020102060b0a0a0b070404040100080a0d0d0806090803010000000e09070b0d08030100000000000b0e0b08050100000000000e0b080805010000000000000a0805040100000000000000070402010000000000000000020100⟩
def a276 : Packed := ⟨(-636,1448),.north,0x101010101010000010101030504040402010001040607070a080404020102060b0a0b0d080505040100080a0d0e09070a0803010000000e09070b0d08030100000000000b0e0b08050100000000000e0b080805010000000000000a0805040100000000000000070402010000000000000000020100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a276 20 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a276 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a276 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRLLRLLLRRLRR
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLRLLLRRLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLRLLLRRLRR.blank_if_entry
