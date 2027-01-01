import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLLRLRLLLRRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1707,1041,9,12⟩,0x3ffffffffffffffeff7f8f87c78,⟨[.left,.left,.left,.right,.left,.left,.right,.left,.right,.left,.left,.left,.right,.right,.left,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 15803411194
def period : Nat := 284

def a0 : Packed := ⟨(-1701,1041),.north,0x3030101030300000506060404070300000906060607040100000906060706040100000906070606050200000008060606050200000008070706060300000000000a08050300000000000a090300000000000b080803000000⟩
def a64 : Packed := ⟨(-1701,1051),.north,0x303000000000000000307040101030300000607060404070300000a070606070401000009080908060401000009070a0806050200000008060809070401000008070a0a080501000000000c0a050300000000000b0b0400000000000c090904000000⟩
def a128 : Packed := ⟨(-1705,1045),.south,0x303030301010303000307060604040703000607060606070603000a070606070606030009080908060605020009070a0806050402000008060809070401000008070a0a080501000000000c0a050300000000000b0b0400000000000c090904000000⟩
def a192 : Packed := ⟨(-1701,1047),.south,0x304040301010303000309080604040703000609080606070603000a09080607060603000a09090806060502000a090b080707050200000b0a0a0a0a07010000090a0c0a0a0701000000000c0a060703000000000b0b0403030000000c090904000000⟩
def a256 : Packed := ⟨(-1707,1045),.south,0x30301010303030405060604040703030a09060606070401060a090606070604010a0a090607060605020a0a0a0806060605020a090b080707060401000b0a0a0a0a07010000090a0c0a0a0701000000000c0a060703000000000b0b0403030000000c090904000000⟩
def a284 : Packed := ⟨(-1703,1043),.north,0x30301010303030405060604040703030a09060606070401060a090606070604010a0a090607060605020a0a0a0806060605020a090b080707060603000b0a0a0a0a08050300090a0c0a0a0903000000000c0b080803000000000c0e0603030000000c0a0a04000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a284 28 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a284 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a284 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLLRLRLLLRRLR
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLRLLLRRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLRLLLRRLR.blank_if_entry
