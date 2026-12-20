import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLRLLRLRLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-153,-522,9,7⟩,0x303fffeff7f3f9f8,⟨[.left,.left,.left,.right,.right,.left,.right,.left,.left,.right,.left,.right,.left,.left,.left,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 489420706
def period : Nat := 268

def a0 : Packed := ⟨(-153,-517),.south,0x1000000000000000002070e05070600000002080f03020d00000001060a0b0a0600000001010303020000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-147,-519),.north,0x1000000000000000002070e05080801000002091104040f000000030b0f0f0c0600000105080907040000000101030301010000000000000000000000⟩
def a128 : Packed := ⟨(-147,-521),.north,0x1020000000000000001050a10060808010002070e1506040f000002080f13120c06000001060a0c09040000000101040502010000000001010101000000⟩
def a192 : Packed := ⟨(-147,-519),.south,0x1020000000000000001050a10060808010003080e1506040f0002050a1114120c060002060c0f0f0a040000010508090804010000010103030202000000⟩
def a256 : Packed := ⟨(-151,-519),.north,0x1020000000000000102050a100608080101050a10170806100002070e1517150f070002080f13120d07000001060a0b0a06020000010103030202000000⟩
def a268 : Packed := ⟨(-151,-519),.south,0x1020000000000000102050a10070a090101050a10170a09110002070e15171610070002080f13120d07000001060a0b0a06020000010103030202000000⟩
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
end TurmiteLean.Highways.Frontier.LLLRRLRLLRLRLLLR
#print axioms TurmiteLean.Highways.Frontier.LLLRRLRLLRLRLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLRLLRLRLLLR.blank_if_entry
