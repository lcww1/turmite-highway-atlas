import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRLRRLRRLRLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-560,-235,11,9⟩,0x7c0fcffffffff7fefffffeff,⟨[.left,.left,.right,.left,.right,.left,.right,.right,.left,.right,.right,.left,.right,.left,.right,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 339323039
def period : Nat := 200

def a0 : Packed := ⟨(-550,-231),.west,0xa0c0a0300000000000000050708040000000005050504020305020000050404040503010202000007050404040502000000000003020202020200000000000000000000000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-556,-233),.east,0xb0d0b0602000000000000070a0c0a0300000006060605050708040000060505050504020305020008050404040503010202000003020202020301000000000000000000000100000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-560,-231),.west,0xb0d0b0602000000000000070b0d0b0602000006060605070a0c0a0300060506060605050708040008060505050504020203000004030303030502000000000001010101020200000000000000000000000000000000000000000000000000⟩
def a192 : Packed := ⟨(-550,-235),.east,0xb0d0b0602000000000000070b0d0b0602000006060605070a0c0a0300060506060605050708040008060505050504020305020005050404040503010202000307050404040502000000030403020202020200000001000000000000000000⟩
def a200 : Packed := ⟨(-552,-233),.west,0xb0d0b0602000000000000070b0d0b0602000006060605070a0c0a0300060506060605050708040008060505050504020305020005050404040503010202000407050404040502000002050403020202020200000202000000000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a200 8 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a200 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a200 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRLRRLRRLRLRR
#print axioms TurmiteLean.Highways.Frontier.LLRLRLRRLRRLRLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRLRRLRRLRLRR.blank_if_entry
