import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLLLLRLLLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-235,-1533,9,8⟩,0x637ffffffff7fbfdfc,⟨[.left,.left,.right,.right,.left,.left,.left,.left,.left,.right,.left,.left,.left,.left,.left,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 14115868022
def period : Nat := 396

def a0 : Packed := ⟨(-235,-1527),.south,0x1000000020f00000001080e0009050e00000102070f09070e0000000102090d0b07000000000102050500000000000001010100000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-233,-1531),.north,0x1000000031000000002090f010a070f000002040a110a080e000000020a110e0b0700000001080a070500000000010102030200000000000000010100000000000000000000⟩
def a128 : Packed := ⟨(-231,-1529),.south,0x1020000000310000001080f10010a070f0001080a0c130b080e000101020b14110c0700000001090e0b0600000000010206060200000000000101010100000000000000000000⟩
def a192 : Packed := ⟨(-233,-1529),.south,0x1020000000310000001080f11020d0b100001080e1018130d10000102070f18160e0800000102090e0c0700000000010206060200000000000101010100000000000000000000⟩
def a256 : Packed := ⟨(-231,-1529),.south,0x1020000000310000001080f1103100d100002090f111a170f1000020409101a180e0800000209100f0c0700000001080907060200000001010202010100000000000000000000⟩
def a320 : Packed := ⟨(-229,-1529),.south,0x1020000000310000102080f1103100d1001080f10111a170f100108090b131b180e080101020b14110c0700000001090d0a060200000001020505020100000000010101010000⟩
def a384 : Packed := ⟨(-233,-1529),.south,0x1020000000310000102080f1103100d1001080f11121d1b101001080e1018221c10080102070f18160e0800000102090d0b070200000001020505020100000000010101010000⟩
def a396 : Packed := ⟨(-233,-1529),.south,0x1020000000310000102080f1103100d1001080f11121f1d101001080e1019251e10080102070f19170e0800000102090d0b070200000001020505020100000000010101010000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a384 64 := Zone.leg (by decide +kernel)
theorem part384 : band.Leg a384 a396 12 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a396 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append (Zone.Leg.append part192 part256) (Zone.Leg.append part320 part384)))
theorem closes : band.checked a0 a396 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLLLLLRLLLLLR
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLLLRLLLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLLLRLLLLLR.blank_if_entry
