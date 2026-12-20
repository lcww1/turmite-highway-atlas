import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRLRLRLLLLLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-198,351,9,9⟩,0x7fffffdfeff3f87c3e1c,⟨[.left,.left,.right,.left,.right,.left,.right,.left,.right,.left,.left,.left,.left,.left,.right,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 171914095
def period : Nat := 184

def a0 : Packed := ⟨(-194,351),.west,0x20202020000000000070805020000000000080c080202020000000008070606020000000000000906000000000000000906000000000000000606020000⟩
def a64 : Packed := ⟨(-196,355),.east,0x2020101020200000002050303050200000000080905030102020000080d090203050300000008080808060300000000000b09030200000000000a07000000000000000706020000⟩
def a128 : Packed := ⟨(-194,357),.west,0x20202020000020202070805020000020505080b0701000000090a06060504020000090e0a0303060300000009090808060300000000000b09030200000000000a07000000000000000706020000⟩
def a184 : Packed := ⟨(-196,353),.west,0x20202020000020202070805020000020505080c0802020200090a06080706060200090e0a0404090600000009090808090600000000000b0b060602000000000a0a030202000000000707030000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a184 56 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a184 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a184 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRLRLRLLLLLRR
#print axioms TurmiteLean.Highways.Frontier.LLRLRLRLRLLLLLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRLRLRLLLLLRR.blank_if_entry
