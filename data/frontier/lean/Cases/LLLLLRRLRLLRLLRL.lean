import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLRRLRLLRLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1098,830,8,8⟩,0xf1f3f7fffff3e3c,⟨[.left,.left,.left,.left,.left,.right,.right,.left,.right,.left,.left,.right,.left,.left,.right,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 12481849832
def period : Nat := 248

def a0 : Packed := ⟨(-1094,830),.north,0x101040400000004070d0e040000040b04090d0100000d070b02070100000000070b040000000000000601000000⟩
def a64 : Packed := ⟨(-1096,836),.north,0x404030300000001050c0b03000004070e12080100040b040a0f0301000d070b040a0200000000080d050000000000010701000000⟩
def a128 : Packed := ⟨(-1094,834),.south,0x1010101000000040609080100000107111208010004070f160e0501040b040a100704000d070b040b0300000000080d050000000000010701000000⟩
def a192 : Packed := ⟨(-1094,834),.south,0x101040400000004070c0d040000030a14170b0100050b1318100601050e080c100704000e090d050b0300000000080d050000000000010701000000⟩
def a248 : Packed := ⟨(-1096,832),.north,0x101040400000004070d0e040000040b14190d0100050d171b120701050e0910170b04000e090d08100601000000080e070201000000010702010000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a248 56 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a248 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a248 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLRRLRLLRLLRL
#print axioms TurmiteLean.Highways.Frontier.LLLLLRRLRLLRLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLRRLRLLRLLRL.blank_if_entry
