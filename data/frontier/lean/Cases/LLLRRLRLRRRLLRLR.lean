import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLRLRRRLLRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1736,-512,8,10⟩,0xc7e7f7f7f3fffffffff,⟨[.left,.left,.left,.right,.right,.left,.right,.left,.right,.right,.right,.left,.left,.right,.left,.right],by decide⟩,(-1,-1)⟩
def clock : Nat := 24537964484
def period : Nat := 150

def a0 : Packed := ⟨(-1730,-504),.south,0x5020000000a0b0e0a040100000b080a0e080100000b0a0809090300000c0a080303030000000a04010000000b0e0b0401000000050808050100000001030301010000000000000000000000⟩
def a64 : Packed := ⟨(-1732,-510),.north,0x6030000000b0c0f0b050200000b090b0e090301000b0a08090a0501000c0a090404050100000a05030101010c0f0c0602000000060a0a080300000002050605030000000101020200000000⟩
def a128 : Packed := ⟨(-1732,-510),.north,0x6030000000b0c0f0b050200000b090b0e0a0401000b0a080a0e0801000c0a0a0809090300000a08080303030c0f0d0804010000060a0c0a0401000002050808050100000101030301010000⟩
def a150 : Packed := ⟨(-1731,-505),.south,0x6030000000c0d0f0b050200000c0a0b0e0a0401000c0b080a0e0801000d0b0a0809090300000c0a080303030c10100a04010000060b0e0b0401000002050808050100000101030301010000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a150 22 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a150 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a150 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRLRLRRRLLRLR
#print axioms TurmiteLean.Highways.Frontier.LLLRRLRLRRRLLRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLRLRRRLLRLR.blank_if_entry
