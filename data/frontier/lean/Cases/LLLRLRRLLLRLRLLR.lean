import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLRRLLLRLRLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-371,187,12,8⟩,0x37f3ffdfffff3ff01f01c00c,⟨[.left,.left,.left,.right,.left,.right,.right,.left,.left,.left,.right,.left,.right,.left,.left,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 218052086
def period : Nat := 228

def a0 : Packed := ⟨(-361,191),.north,0x30300000202000000030404070806060602000000000a0a0a0c0f0d05000000000000000000000b04000000000000000000000703000000000000000000000000000000⟩
def a64 : Packed := ⟨(-367,193),.north,0x20202020002020000030303060706020002060505080909090906020000000b0b0b0d0f0d05020200000000000000000b04000000000000000000000703000000000000000000000000000000⟩
def a128 : Packed := ⟨(-369,187),.south,0x2020000000000000002020002060504030002020002060505090b09030002060505090b0b0c0b07030000000b0b0b0d0f0e07040300000000000000000b06020000000000000000000704010000000000000000000000000000⟩
def a192 : Packed := ⟨(-367,191),.north,0x20200000202000000030301030605050602020200040907070a0c0c0500020605060b0c0d0e0d0a040000000b0b0b0d10100a060300000000000000000c08030000000000000000000806020000000000000000000002020000⟩
def a228 : Packed := ⟨(-363,193),.north,0x30300000202000000030404070806060602020200050a0a0a0c0f0d0500020605060b0c0d10100b040000000b0b0b0d10100b070300000000000000000c08030000000000000000000806020000000000000000000002020000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a228 36 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a228 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a228 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLRRLLLRLRLLR
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRLLLRLRLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRLLLRLRLLR.blank_if_entry
